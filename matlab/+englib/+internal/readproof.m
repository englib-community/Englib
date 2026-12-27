function [proof, files] = readproof(file, subject)
%READPROOF  Read a stored proof, by the rules of docs/stored-proofs.md (internal).
%   Raises englib:StaleProof unless every part of the file agrees with the others and with its
%   certificates, and, if SUBJECT is given, unless it is the subject. PROOF is a struct with the
%   fields of englib.Proof, FILES the paths of the certificates. It does not run the checker, and
%   does not compare the network and the claim with those of the certificates.
  try
    [proof, files] = consistent(file);
    if nargin > 1 && ~isempty(subject)
      need(strcmp(subject, proof.subject), ['it is not the proof that this program expects: ' ...
                                            'its subject is ' proof.subject]);
    end
  catch err
    error('englib:StaleProof', 'the stored proof %s cannot be used: %s', file, err.message);
  end
end

function [proof, files] = consistent(file)
  need(englib.internal.filethere(file), 'there is no such file (prove the claim first)');
  d = englib.internal.parsejson(englib.internal.readbytes(file));
  need(isobject_(d) && isfield(get(d, 'englibProof'), 'number'), 'it is not a stored proof');
  version = get(d, 'englibProof');
  need(strcmp(version.number, '1'), ...
       ['its format is version ' version.number ', and this program reads version 1']);
  fields = {'englibProof', 'name', 'function', 'subject', 'parts', 'domain', 'claim', ...
            'arithmetic', 'evidence', 'summary', 'checker', 'certificates'};
  if any(strcmp('networkFile', d.keys))
    only(get(d, 'networkFile'), {'file', 'sha256'});
    fields{end+1} = 'networkFile';
  end
  only(d, fields);
  arithmetic = text(d, 'arithmetic');
  text(d, 'summary');
  only(get(d, 'checker'), {'englib', 'commit', 'lean'});

  % The SHA-256 of each part, and one for all of them.
  what = text(d, 'function');
  need(any(strcmp(what, {'network', 'formula'})), 'it is about neither a network nor a formula');
  parts = get(d, 'parts');
  only(parts, {'arithmetic', 'claim', 'domain', what});
  lines = cellfun(@(k) [k ' ' text(parts, k) char(10)], {'arithmetic', 'claim', 'domain', what}, ...
                  'UniformOutput', false);                                  % sorted by key
  need(strcmp(sha([lines{:}]), text(d, 'subject')), 'its subject does not agree with its parts');
  need(strcmp(text(parts, 'arithmetic'), arithmetic), 'its arithmetic was edited');
  claim = get(d, 'claim');
  only(claim, {'text', 'clauses'});
  clauses = texts(get(claim, 'clauses'));
  need(~isempty(clauses), 'it claims nothing');
  lines = cellfun(@(t) [t char(10)], [{text(claim, 'text')}, clauses], 'UniformOutput', false);
  need(strcmp(sha([lines{:}]), text(parts, 'claim')), 'its claim was edited');

  % The domain: the exact ends, and the ends for doubles.
  inputs = list(get(d, 'domain'));
  need(~isempty(inputs), 'it has no inputs');
  for k = 1:numel(inputs)
    only(inputs{k}, {'name', 'low', 'high', 'lowDouble', 'highDouble'});
  end
  all_ = @(key) cellfun(@(o) text(o, key), inputs, 'UniformOutput', false);
  names = all_('name');
  need(numel(unique(names)) == numel(names), 'two inputs have the same name');
  need(isempty(strfind([names{:}], char(10))), 'an input has a strange name');
  low = all_('low');
  high = all_('high');
  lines = cellfun(@(a, b, n) [a ' ' b ' ' n char(10)], low, high, names, 'UniformOutput', false);
  need(strcmp(sha([lines{:}]), text(parts, 'domain')), 'its domain was edited');
  doubles = @(key) cellfun(@(o) str2double(number(o, key)), inputs);
  lowDouble = doubles('lowDouble');
  highDouble = doubles('highDouble');
  nearest(low, lowDouble, 1, names);
  nearest(high, highDouble, -1, names);
  need(~above(low, high), 'the range of an input is empty');

  % Each certificate: its bytes, and the box and the arithmetic that it is about.
  certificates = list(get(d, 'certificates'));
  need(~isempty(certificates), 'it has no certificate');
  files = cell(1, numel(certificates));
  for k = 1:numel(certificates)
    c = certificates{k};
    only(c, {'file', 'sha256', 'kind'});
    name = text(c, 'file');
    need(~isempty(name) && ~any(strcmp(name, {'.', '..'})) && ...
         ~any(ismember(double(name), [0, double('/\:')])), ...
         ['"' name '" is not the name of a file beside it']);
    path = fullfile(fileparts(file), englib.internal.fromutf8(name));
    need(englib.internal.filethere(path), ['its certificate ' name ' is missing']);
    bytes = englib.internal.readbytes(path);
    need(strcmp(sha(bytes), text(c, 'sha256')), ['its certificate ' name ' was changed']);
    cert = englib.internal.parsejson(bytes, {'kind', 'inputs', 'inputLow', 'inputHigh', ...
                                             'format', 'integers', 'float'});
    kind = text(cert, 'kind');
    need(strcmp(kind, text(c, 'kind')), ['its certificate ' name ' is of another kind']);
    if strcmp(kind, 'robust')
      box = list(get(cert, 'inputs'));
      boxLow = cellfun(@(i) get(i, 'lo'), box, 'UniformOutput', false);
      boxHigh = cellfun(@(i) get(i, 'hi'), box, 'UniformOutput', false);
    else
      need(any(strcmp(kind, {'relu-bounds', 'relu-float-bounds', 'relu-proof', 'relu-deployed', ...
                             'net-graph-bounds', 'net-graph-float-bounds', 'net-graph-proof', ...
                             'net-graph-deployed'})), ...
           ['a certificate of the kind ' kind ' cannot be used']);
      boxLow = list(get(cert, 'inputLow'));
      boxHigh = list(get(cert, 'inputHigh'));
    end
    need(numel(boxLow) == numel(low) && numel(boxHigh) == numel(high) && ...
         ~above(boxLow, low) && ~above(high, boxHigh), ...
         ['its domain is wider than that of its certificate ' name]);
    if any(strcmp('integers', cert.keys)), format = 'integers';
    elseif strcmp(kind, 'relu-deployed'), format = text(get(cert, 'float'), 'format');
    elseif ~isempty(regexp(kind, 'float|deployed', 'once')), format = text(cert, 'format');
    else, format = 'real';
    end
    need(strcmp(format, arithmetic), ['its certificate ' name ' is about another arithmetic']);
    files{k} = path;
  end

  show = @englib.internal.fromutf8;
  proof = struct('file', file, 'name', show(text(d, 'name')), ...
                 'claim', show(text(claim, 'text')), 'arithmetic', arithmetic, ...
                 'inputs', {cellfun(show, names, 'UniformOutput', false)}, ...
                 'low', lowDouble, 'high', highDouble, 'lowExact', {low}, 'highExact', {high}, ...
                 'evidence', {cellfun(show, texts(get(d, 'evidence')), 'UniformOutput', false)}, ...
                 'subject', text(d, 'subject'));
end

% --- The numbers -------------------------------------------------------------------------------

function nearest(ends, x, side, names)
% Each end is in lowest terms, and x holds the nearest double at it or inside the range: the least
% one at or above a low end (side 1), the greatest one at or below a high end (side -1).
  % The usual ends are settled at once: n/d with an odd n of up to 2^53 and a power of two d, or an
  % integer. A double holds n, d and n/d exactly.
  [n, d, plain, numerator, denominator] = partsof(ends);
  [half, ~] = log2(d);                          % 0.5 for a power of two
  sure = plain & abs(n) <= 2^53 & half == 0.5 & (d == 1 | mod(n, 2) == 1) & n ./ d == x;
  sure(sure) = holds(n(sure), numerator(sure)) & holds(d(sure), denominator(sure));
  for k = find(~sure)
    need(englib.internal.inlowestterms(ends{k}), [ends{k} ' is not in lowest terms']);
    need(isfinite(x(k)), 'an end for doubles is not finite');
    r = englib.internal.fraction(ends{k});
    past = beside(x(k), -side);
    good = side * englib.internal.compare(englib.internal.fraction(x(k)), r) >= 0 && ...
           (isinf(past) || side * englib.internal.compare(englib.internal.fraction(past), r) < 0);
    need(good, ['the ends of ' names{k} ' for doubles were edited']);
  end
end

function y = beside(x, side)                    % the double next to x, above or below it
  if x == 0, y = side * 2^-1074; return, end
  y = typecast(typecast(abs(x), 'int64') + int64(side * sign(x)), 'double');
  if x < 0, y = -y; end
end

function yes = above(a, b)
% Whether any number of a is above that of b: texts, or numbers of a certificate.
  written = @(c) cellfun(@(v) wording(v), c, 'UniformOutput', false);
  a = written(a);
  b = written(b);
  [na, da, sa] = partsof(a);
  [nb, db, sb] = partsof(b);
  u = na ./ da;                                 % rounded: so only a clear difference counts
  v = nb ./ db;
  sure = strcmp(a, b) | (sa & sb & u < v - 1e-12 * max(abs(u), abs(v)));
  yes = false;
  for k = find(~sure)
    yes = yes || englib.internal.compare(value(a{k}), value(b{k})) > 0;
  end
end

function t = wording(v)
% A number as text: that of a fraction, or a JSON number after the sign '='.
  if ischar(v)
    need(~strncmp(v, '=', 1), 'a number is missing in a certificate');
    t = v;
    return
  end
  need(isfield(v, 'number'), 'a number is missing in a certificate');
  t = v.number;
  if any(t == '.' | t == 'e' | t == 'E'), t = ['=' t]; end
end

function r = value(t)
  if t(1) == '=', t = struct('number', t(2:end)); end
  r = englib.internal.fraction(t);
end

function [n, d, plain, numerator, denominator] = partsof(t)
% The parts of the texts 'n/d' that have no zeros in front and are not too long, as the nearest
% doubles and as texts. The others are not plain.
  at = regexp(t, '^(?:0|-?[1-9][0-9]{0,15})(?:/(?!1$)[1-9][0-9]{0,299})?$', 'once');
  plain = ~cellfun('isempty', at) & cellfun('isempty', strfind(t, char(10)));
  numerator = regexprep(t, '/.*', '');
  denominator = repmat({'1'}, size(t));
  slash = plain & ~cellfun('isempty', strfind(t, '/'));
  denominator(slash) = regexprep(t(slash), '.*/', '');
  n = NaN(size(t));
  n(plain) = str2double(numerator(plain));
  d = str2double(denominator);
end

function yes = holds(x, t)                      % whether each double is the integer of its text
  yes = false(size(x));
  if isempty(x), return, end
  written = sprintf('%.0f ', x);
  yes = strcmp(strsplit(written(1:end-1), ' '), t);
end

% --- The JSON values of englib.internal.parsejson ----------------------------------------------

function need(ok, why)
  if ~ok, error('englib:Damaged', '%s', why); end
end

function yes = isobject_(v)
  yes = isstruct(v) && isfield(v, 'keys');
end

function v = get(o, key)
  k = [];
  if isobject_(o), k = find(strcmp(key, o.keys)); end
  need(~isempty(k), ['the field ' key ' is missing']);
  v = o.values{k};
end

function only(o, names)                         % these fields and no others
  need(isobject_(o), 'an object is missing');
  extra = setdiff(o.keys, names);
  need(isempty(extra), ['unknown field ' strjoin(extra, ', ')]);
  for k = 1:numel(names), get(o, names{k}); end
end

function t = text(o, key)
  t = get(o, key);
  need(ischar(t), ['the field ' key ' is not a text']);
end

function t = number(o, key)
  t = get(o, key);
  need(isfield(t, 'number'), ['the field ' key ' is not a number']);
  t = t.number;
end

function c = list(c)
  need(iscell(c), 'a list is missing');
end

function c = texts(c)
  need(iscell(c) && all(cellfun(@ischar, c)), 'a list of texts is missing');
end

function hex = sha(bytes)
  hex = englib.internal.sha256(bytes);
end
