function v = parsejson(bytes, keep)
%PARSEJSON  Read JSON exactly and strictly (internal).
%   V = parsejson(BYTES) reads the UTF-8 bytes of a JSON text. Unlike jsondecode it keeps each
%   number as the text that is written, and it refuses repeated fields, NaN, infinities, bytes that
%   are not UTF-8 and any other text that is not JSON.
%   V = parsejson(BYTES, KEEP) reads the whole text too, but gives back only the fields of the
%   object that the cell array KEEP names, so the weights of a large network cost little.
%
%   An object is a struct with the fields keys and values (cell arrays), a list is a cell array, a
%   text is its UTF-8 bytes as char, a number is a struct with the field number (its text), true
%   and false are logical, and null is [].
%
%   It works on all tokens at once, without a loop over the text: that would be slow.
  bytes = uint8(bytes(:)');
  if nargin < 2, keep = {}; end
  s = plain(bytes);
  [from, to] = tokens(s);
  n = numel(from);
  if n == 0, bad(1); end

  % The kind of each token, and the object or list that it is in: the last one opened, one level
  % up. Sorting by level, then by place, finds it for all tokens at once.
  c = s(from);
  opens = c == '{' | c == '[';
  closes = c == '}' | c == ']';
  after = cumsum(opens - closes);              % how many are open after each token
  if any(after < 0), bad(from(find(after < 0, 1))); end
  if after(end) ~= 0, bad(numel(s)); end
  maxDepth = 1000;
  if any(after > maxDepth), fail('it is nested too deeply'); end
  level = after - opens + closes;              % of what the token is in; a bracket closes its own
  opener = find(opens);
  inside = find(level > 0);
  step = 2 * n + 2;
  [~, order] = sort([after(opener) * step + 2 * opener, level(inside) * step + 2 * inside + 1]);
  isOpener = order <= numel(opener);
  latest = cumsum(isOpener);
  [~, byPlace] = sort(opener + after(opener) * step);
  up = zeros(1, n);
  up(inside(order(~isOpener) - numel(opener))) = opener(byPlace(latest(~isOpener)));
  inObject = false(1, n);
  inObject(up > 0) = c(up(up > 0)) == '{';

  % What may follow what.
  before = [' ', c(1:end-1)];
  text = c == '"';
  key = text & inObject & (before == '{' | before == ',');
  starts = opens | ~(closes | c == ',' | c == ':');
  ends = ~(opens | key | c == ',' | c == ':');           % a value ends here
  ok = true(1, n);
  ok(1) = starts(1);
  p = 1:n-1;  q = 2:n;                                    % each token and the next one
  ok(q) = (c(p) == '{' & (key(q) | c(q) == '}')) ...
        | (c(p) == '[' & (starts(q) | c(q) == ']')) ...
        | (c(p) == ':' & starts(q)) ...
        | (c(p) == ',' & ((inObject(q) & key(q)) | (~inObject(q) & starts(q)))) ...
        | (key(p) & c(q) == ':') ...
        | (ends(p) & after(p) > 0 & (c(q) == ',' | closes(q)));
  ok(closes) = ok(closes) & (c(closes) == '}') == inObject(closes);
  if ~all(ok), bad(from(find(~ok, 1))); end

  % No field is repeated.
  at = find(key);
  keys = textsOf(at);
  if numel(at) > 1
    [~, ~, id] = unique(keys);
    [pairs, ~, which] = unique(up(at) * (numel(at) + 1) + id(:)');
    if numel(pairs) < numel(at)
      count = accumarray(which(:), 1);
      fail(sprintf('the field %s is repeated', keys{find(count(which) > 1, 1)}));
    end
  end
  if ~isempty(strfind(s, '\u')), halves(regexp(s, '\\u[dD][89a-fA-F]', 'start')); end

  if isempty(keep)
    v = value(1);
  else
    if c(1) ~= '{', fail('it is not a JSON object'); end
    v = struct('keys', {{}}, 'values', {{}});
    for k = find(up(at) == 1)
      if any(strcmp(keys{k}, keep))
        v.keys{end+1} = keys{k};
        v.values{end+1} = value(at(k) + 2);
      end
    end
  end

  function [v, t] = value(t)                    % the value at token t, and its last token
    switch c(t)
      case '{'
        v = struct('keys', {{}}, 'values', {{}});
        while c(t) ~= '}'
          t = t + 1;                            % a key, or the end of an empty object
          if c(t) == '}', break, end
          v.keys(end+1) = textsOf(t);
          [v.values{end+1}, t] = value(t + 2);
          t = t + 1;
        end
      case '['
        v = {};
        while c(t) ~= ']'
          t = t + 1;
          if c(t) == ']', break, end
          [v{end+1}, t] = value(t);
          t = t + 1;
        end
      case '"'
        v = textsOf(t);
        v = v{1};
      case {'t', 'f'}
        v = c(t) == 't';
      case 'n'
        v = [];
      otherwise
        v = struct('number', s(from(t):to(t)));
    end
  end

  function out = textsOf(t)                     % the texts at the tokens t, without escapes
    out = cell(1, numel(t));
    for i = 1:numel(t)
      out{i} = char(bytes(from(t(i))+1 : to(t(i))-1));
    end
    for i = find(~cellfun('isempty', strfind(out, '\')))
      out{i} = unescape(out{i});
    end
  end

  function halves(at)                           % 😀: both halves of a character
    k = 1;
    while k <= numel(at)
      p = at(k);
      if mod(sum(cumprod(double(s(p-1:-1:1) == '\'))), 2) == 1
        k = k + 1;                              % an escaped backslash, then the letter u
        continue
      end
      second = k < numel(at) && at(k+1) == p + 6 && any(s(p+3) == '89abAB') && ...
               any(s(p+9) == 'cdefCDEF');
      if ~second, bad(p); end
      k = k + 2;
    end
  end
end

function [from, to] = tokens(s)
% The first and last place of each token: a text, a mark { } [ ] : , or a word (a number, true,
% false or null). All else is white space. (One regular expression says the same, but takes
% Octave 10 microseconds for each token.)
  n = numel(s);
  s = [s, blanks(6)];                             % so that places after the end can be read
  slash = s == '\';
  quote = s == '"';
  escape = false(size(s));                        % a backslash that starts an escape
  if any(slash)
    place = 1:numel(s);
    other = place;  other(slash) = 0;
    run = place - cummax(other);                  % which backslash of a row this is
    escape = slash & mod(run, 2) == 1;
    quote(2:end) = quote(2:end) & ~escape(1:end-1);
  end
  q = find(quote);
  if mod(numel(q), 2) == 1, bad(q(end)); end
  first = q(1:2:end);  last = q(2:2:end);
  text = cumsum(quote) > 2 * floor(cumsum(quote) / 2) | quote;

  white = s == ' ' | s == char(10) | s == char(13) | s == char(9);
  wrong = (white & s ~= ' ' & text) | (slash & ~text);
  if any(wrong), bad(find(wrong, 1)); end
  e = find(escape);
  if ~isempty(e)
    after = s(e + 1);
    u = after == 'u';
    hex = (s >= '0' & s <= '9') | (s >= 'a' & s <= 'f') | (s >= 'A' & s <= 'F');
    good = ismember(after, '"\/bfnrt') | ...
           (u & hex(min(e+2, end)) & hex(min(e+3, end)) & hex(min(e+4, end)) & hex(min(e+5, end)));
    if ~all(good), bad(e(find(~good, 1))); end
  end

  mark = ~text & (s == '{' | s == '}' | s == '[' | s == ']' | s == ':' | s == ',');
  word = ~(text | mark | white);
  a = find(word & ~[false, word(1:end-1)]);       % where each word starts and ends
  b = find(word & ~[word(2:end), false]);
  words(s, a, b, word);
  from = [first, find(mark), a];
  [from, order] = sort(from);
  to = [last, find(mark), b];
  to = to(order);
  if any(to > n), bad(n); end
end

function words(s, a, b, word)
% Each word, from a to b, must be a number, true, false or null.
  ok = false(size(a));
  for name = {'true', 'false', 'null'}
    w = name{1};
    k = find(s(a) == w(1) & b - a + 1 == numel(w));
    for i = 2:numel(w), k = k(s(a(k) + i - 1) == w(i)); end
    ok(k) = true;
  end

  % In a number each character fits those beside it, and there is one point and one exponent at
  % most, in this order.
  digit = word & s >= '0' & s <= '9';
  minus = word & s == '-';
  plus = word & s == '+';
  point = word & s == '.';
  ten = word & (s == 'e' | s == 'E');
  prev = @(m) [false, m(1:end-1)];
  next = @(m) [m(2:end), false];
  start = word & ~prev(word);
  first = digit & (start | prev(start & minus));
  fits = (digit & ~(first & s == '0' & next(digit))) ...
       | (minus & (start | prev(ten)) & next(digit)) ...
       | (plus & prev(ten) & next(digit)) ...
       | (point & prev(digit) & next(digit)) ...
       | (ten & prev(digit) & next(digit | minus | plus));
  tens = cumsum(ten);
  at = find(point);
  which = cumsum(start);
  fits(at) = fits(at) & tens(at) == tens(a(which(at)));
  ok = ok | (count(word & ~fits, a, b) == 0 & count(point, a, b) <= 1 & count(ten, a, b) <= 1);
  if ~all(ok), bad(a(find(~ok, 1))); end
end

function n = count(mask, a, b)
% How many places from a to b are in the mask.
  sums = [0, cumsum(mask)];
  n = sums(b + 1) - sums(a);
end

function s = plain(bytes)
% The text with the letter x for each byte outside of ASCII, once these are well-formed UTF-8
% (Unicode, table 3-7). It has the same length, and the same tokens.
  if any(bytes < 32 & bytes ~= 9 & bytes ~= 10 & bytes ~= 13)
    bad(find(bytes < 32 & bytes ~= 9 & bytes ~= 10 & bytes ~= 13, 1));
  end
  high = bytes > 127;
  if any(high)
    b = [double(bytes), 32, 32, 32];
    two = b >= 194 & b <= 223;  three = b >= 224 & b <= 239;  four = b >= 240 & b <= 244;
    later = [false, two(1:end-1) | three(1:end-1) | four(1:end-1)] | ...
           [false, false, three(1:end-2) | four(1:end-2)] | [false, false, false, four(1:end-3)];
    next = [b(2:end), 32];
    wrong = later ~= (b >= 128 & b <= 191) | b == 192 | b == 193 | b > 244 | ...
            (b == 224 & next < 160) | (b == 237 & next > 159) | ...
            (b == 240 & next < 144) | (b == 244 & next > 143);
    if any(wrong), bad(find(wrong, 1)); end
    bytes(high) = uint8('x');
  end
  s = char(bytes);
end

function out = unescape(t)
  out = '';
  k = 1;
  while k <= numel(t)
    if t(k) ~= '\'
      out(end+1) = t(k);
      k = k + 1;
    elseif t(k+1) == 'u'
      u = hex2dec(t(k+2:k+5));
      k = k + 6;
      if u >= 55296 && u < 56320                          % D800 to DBFF: the first half
        u = 65536 + (u - 55296) * 1024 + hex2dec(t(k+2:k+5)) - 56320;
        k = k + 6;
      end
      out = [out, char(utf8(u))];
    else
      code = char([34 92 47 8 12 10 13 9]);
      out(end+1) = code('"\/bfnrt' == t(k+1));
      k = k + 2;
    end
  end
end

function b = utf8(u)
  if u < 128
    b = u;
  elseif u < 2048
    b = [192 + floor(u / 64), 128 + mod(u, 64)];
  elseif u < 65536
    b = [224 + floor(u / 4096), 128 + mod(floor(u / 64), 64), 128 + mod(u, 64)];
  else
    b = [240 + floor(u / 262144), 128 + mod(floor(u / 4096), 64), ...
         128 + mod(floor(u / 64), 64), 128 + mod(u, 64)];
  end
end

function bad(at)
  fail(sprintf('it is not JSON (byte %d)', at));
end

function fail(why)
  error('englib:Damaged', '%s', why);
end
