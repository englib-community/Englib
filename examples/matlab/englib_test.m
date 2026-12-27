function englib_test(varargin)
% Tests of the MATLAB and Octave functions that need no Python: every case of
% ../stored-proofs/cases.json, the guard with several kinds of input, the certificate writer, and
% the failures. It stops with an error if one fails.
%
%   englib_test                     all tests (needs the checker: see "help englib.setup")
%   englib_test('nochecker')        without those that run the checker
%   englib_test('python')           those of the functions that run Python
%   englib_test('files', folder)    compare the reader with a list: folder/expected.txt holds lines
%                                   "p0.json ok" or "p0.json stale"
  here = fileparts(mfilename('fullpath'));
  source = fullfile(here, '..', '..', 'matlab');
  if exist(source, 'dir') == 7, addpath(source); end
  if nargin == 2, files(varargin{2}); return, end
  if nargin == 1 && strcmp(varargin{1}, 'python')
    python();
    fprintf('all tests passed\n');
    return
  end
  samples = fullfile(here, '..', 'stored-proofs');
  mode = getenv('ENGLIB_MODE');
  back = onCleanup(@() setenv('ENGLIB_MODE', mode));
  setenv('ENGLIB_MODE', '');
  cases(samples);
  guards(samples);
  texts();
  hashes();
  if nargin == 0, checker(samples); end
  fprintf('all tests passed\n');
end

function cases(samples)
  list = englib.internal.parsejson(englib.internal.readbytes(fullfile(samples, 'cases.json')));
  passed = 0;
  left = 0;
  for k = 1:numel(list)
    c = list{k};
    file = fullfile(samples, field(c, 'file'));
    options = {'mode', 'stored'};
    if has(c, 'subject'), options = [options, {'subject', field(c, 'subject')}]; end
    if has(c, 'optional'), left = left + 1; continue, end        % the network and the clauses
    if ~field(c, 'read')
      fails(@() englib.loadProof(file, options{:}), 'englib:StaleProof', field(c, 'why'));
    else
      proof = englib.loadProof(file, options{:});
      calls = field(c, 'calls');
      for i = 1:numel(calls)
        given = field(calls{i}, 'inputs');
        x = cellfun(@(n) input_(field(given, n)), proof.inputs);
        inside = field(calls{i}, 'inside');
        v = num2cell(x);
        what = sprintf('%s: call %d', field(c, 'file'), i);
        expect(isequal(proof.covers(v{:}), inside) && isequal(proof.covers(x'), inside), what);
        if inside, proof.require(v{:});
        else, fails(@() proof.require(v{:}), 'englib:OutsideProof', what);
        end
      end
    end
    passed = passed + 1;
  end
  fprintf('%d cases passed, %d optional ones left out\n', passed, left);
end

function guards(samples)
  pump = englib.loadProof(fullfile(samples, 'pump.json'), 'mode', 'stored');
  beam = englib.loadProof(fullfile(samples, 'beam.json'), 'mode', 'stored');
  past = 0.300000011920929;                     % the double after the end, which rounds to it
  expect(~pump.covers(0.5, past) && pump.covers(0.5, single(past)), 'single and double');
  f = pump.guard(@(flow, vibration) flow + vibration);
  expect(isequal(f(0.5, past), single(0.5) + single(0.3)) && isa(f(0.5, 0.1), 'single'), ...
         'a double is rounded for a proof in single');
  expect(isequal(f([0 0.5], 0.25), single([0.25 0.75])), 'arrays');
  fails(@() f([0 2], 0.25), 'englib:OutsideProof', 'one element outside');
  fails(@() f(0.5, NaN), 'englib:OutsideProof', 'NaN');
  fails(@() f(0.5, []), 'englib:OutsideProof', 'an empty array');
  fails(@() f(0.5, 0.1i), 'englib:OutsideProof', 'a complex number');
  fails(@() f(0.5), 'englib:InvalidInput', 'too few inputs');
  fails(@() f('0', 0.1), 'englib:InvalidInput', 'a text');
  fails(@() f(true, 0.1), 'englib:InvalidInput', 'a logical');
  g = pump.guard(@(x) sum(x));
  expect(isequal(g([0.5; 0.25]), single(0.75)), 'one vector');
  g = pump.guard(@(s) s.flow - s.vibration);
  expect(isequal(g(struct('vibration', 0.25, 'flow', 1, 'other', 'a')), single(0.75)), 'a struct');
  fails(@() g(struct('flow', 1)), 'englib:InvalidInput', 'a field is missing');
  g = pump.guard(@two);
  [a, b] = g(1, 0);
  expect(a == 1 && b == 0, 'two outputs');
  pump.guard(@none);
  g = pump.guard(@none);
  g(1, 0);
  fails(@() pump.guard(@(vibration, flow) 1), 'englib:InvalidInput', 'swapped');
  fails(@() pump.guard(@two, {'vibration', 'flow'}), 'englib:InvalidInput', 'swapped names');
  pump.guard(@two, {'flow', 'vibration'});
  fails(@() pump.guard(@(a) 1, {'a'}), 'englib:InvalidInput', 'other names');
  fails(@() pump.guard(@(a, b, c) 1), 'englib:InvalidInput', 'too many parameters');
  expect(isequal(pump.covers([0 2; 0.5 NaN], 0.1), logical([1 0; 1 0])), 'covers with a matrix');
  expect(beam.covers(int32(25000), 6) && ~beam.covers(uint64(25001), 6), 'integers');
  h = beam.guard(@(w, L) w * L^2 / 8);
  expect(h(int16(20000), 6) == 90000, 'an integer is calculated with as a double');
  tiny = realmin / 2^52;
  expect(~pump.covers(-tiny, 0) && pump.covers(tiny, 0) && pump.covers(-0, 0), 'tiny numbers');
  try
    f(0.5, 0.4);
  catch err
    expect(~isempty(strfind(err.message, 'vibration = 0.4 ')), 'the message names the input');
  end
  fails(@() englib.loadProof(fullfile(samples, 'pump.json'), 'mode', 'auto'), ...
        'englib:InvalidInput', 'a mode that does not exist here');
  setenv('ENGLIB_MODE', 'stored');
  englib.loadProof(fullfile(samples, 'pump.json'));
  setenv('ENGLIB_MODE', 'sotred');
  fails(@() englib.loadProof(fullfile(samples, 'pump.json')), 'englib:InvalidInput', 'ENGLIB_MODE');
  setenv('ENGLIB_MODE', '');
  if exist('OCTAVE_VERSION', 'builtin') == 0    % tables: MATLAB only
    T = table([0.5; 0.5], [0.2; 0.4], 'VariableNames', {'flow', 'vibration'});
    expect(isequal(pump.covers(T), [true; false]), 'covers with a table');
    g = pump.guard(@(t) t.flow + t.vibration);
    expect(isa(g(T(1, :)), 'single'), 'a table');
    fails(@() g(T), 'englib:OutsideProof', 'a row of a table outside');
    expect(strcmp(englib.internal.encode(T), ...
                  '[{"flow":0.5,"vibration":0.2},{"flow":0.5,"vibration":0.4}]'), 'table to JSON');
  end
end

function [a, b] = two(flow, vibration)
  a = flow;
  b = vibration;
end

function none(flow, vibration) %#ok<INUSD>
end

function texts()                                % what the certificate writer gives
  same = @(x, s) expect(strcmp(englib.internal.encode(x), s), ['JSON ' s]);
  same(struct('a', 0.1, 'b', '1/3', 'c', true), '{"a":0.1,"b":"1/3","c":true}');
  same(struct('level', {90 95}, 'hours', {4 2}), '[{"level":90,"hours":4},{"level":95,"hours":2}]');
  same([1 2; 3 4.5], '[[1,2],[3,4.5]]');
  same({1, {2}, [], {}, [1; 2]}, '[1,[2],[],[],[1,2]]');
  same(['say "a\b"' char(10)], '"say \"a\\b\"\u000a"');
  same([1/3, 1e23, -0, 5e-324], '[0.3333333333333333,1e+23,0,4.94065645841247e-324]');
  same(int64(9007199254740993), '9007199254740993');
  same(single(0.1), '0.10000000149011612');
  same(sparse([1 0; 0 1]), '[[1,0],[0,1]]');
  fails(@() englib.internal.encode(struct('a', [1 NaN])), 'englib:InvalidInput', 'NaN');
  fails(@() englib.internal.encode(Inf), 'englib:InvalidInput', 'Inf');
  fails(@() englib.internal.encode(1i), 'englib:InvalidInput', 'a complex number');
  fails(@() englib.internal.encode(@sin), 'englib:InvalidInput', 'a function');
  bad = {'', '{', '[1,]', '[1 2]', '01', '1.', '[NaN]', '{"a":1,"a":2}', '{"a":1,"a":2}', ...
         '"\ud800"', ['"' char(255) '"'], '[1}', '{"a" 1}', '1 2', 'nul', '1.5.2', '1e5.2', '+1'};
  for k = 1:numel(bad)
    fails(@() englib.internal.parsejson(bad{k}), 'englib:Damaged', ['not JSON: ' bad{k}]);
  end
end

function hashes()                               % the ways to calculate a SHA-256 agree
  ways = {'plain'};
  if usejava('jvm'), ways{end+1} = 'java'; end
  if exist('hash', 'builtin') ~= 0, ways{end+1} = 'octave'; end
  abc = 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad';     % FIPS 180-4
  for k = 1:numel(ways)
    expect(strcmp(englib.internal.sha256('abc', ways{k}), abc), ['SHA-256, ' ways{k}]);
    for n = [0 55 56 63 64 65 200]
      b = uint8(mod((1:n) * 37 + n, 256));
      expect(strcmp(englib.internal.sha256(b, ways{k}), englib.internal.sha256(b, 'plain')), ...
             sprintf('SHA-256 of %d bytes, %s', n, ways{k}));
    end
  end
end

function checker(samples)
  day = @(levels) struct('kind', 'noise-dose', 'country', 'US', 'law', '29-cfr-1910-95', ...
                         'periods', {arrayfun(@(x) struct('level', x, 'hours', 4), levels, ...
                                              'UniformOutput', false)});
  r = englib.require(day([90 80]));
  expect(strcmp(r.verdict, 'complies') && ~isempty(r.evidence), 'require');
  fails(@() englib.require(day([100 80])), 'englib:NotProven', 'require');
  r = englib.check({day(90), day([100 80])});
  expect(isequal([r.ok], [true false]) && ~isempty(r(2).error), 'check with two');
  fails(@() englib.require(day(90), 'verdict', 'other'), 'englib:NotProven', 'another verdict');
  englib.require(fullfile(samples, 'beam.ec0b4cdea0a9.cert.json'));
  englib.require(fullfile(samples, 'beam.json'));
  fails(@() englib.require(fullfile(samples, 'refuse_subject.json')), 'englib:StaleProof', ...
        'a stored proof that is stale');
  fails(@() englib.require('nothing.json'), 'englib:InvalidInput', 'no such file');
  proof = englib.loadProof(fullfile(samples, 'pump.json'), 'mode', 'check');
  expect(strcmp(proof.name, 'pump'), 'the mode check');

  folder = tempname();                          % with a space, a quote and a letter beyond ASCII
  if ispc, folder = [folder ' a b']; else, folder = [folder ' it''s']; end
  mkdir(folder);
  copyfile(fullfile(samples, 'beam*.json'), folder);
  fails(@() englib.loadProof(fullfile(folder, 'pump.json')), 'englib:StaleProof', 'no such proof');
  r = englib.require(folder);
  expect(numel(r) == 1 && r.ok, 'a folder of proofs');
  delete(fullfile(folder, '*.json'));
  fails(@() englib.require(folder), 'englib:InvalidInput', 'an empty folder');
  rmdir(folder);

  before = getenv('ENGLIB_CHECK');
  back = onCleanup(@() setenv('ENGLIB_CHECK', before));
  setenv('ENGLIB_CHECK', fullfile(tempdir(), 'nowhere', 'englib-check'));
  fails(@() englib.require(day(90)), 'englib:CheckerMissing', 'no checker');
  setenv('ENGLIB_MODE', '');
  fails(@() englib.loadProof(fullfile(samples, 'pump.json')), 'englib:CheckerMissing', ...
        'without a mode the checker runs');
end

function python()
  K = [2 -1; -1 2];
  f = [1; 0];
  r = englib.solve(K, f, K \ f, 'limit', [1 0.5]);
  expect(r.ok && ~isempty(r.summary) && numel(r.value) == 2, 'solve');
  expect(~getfield(englib.solve(K, f, [1; 1], 'limit', 0.1, 'strict', false), 'ok'), 'strict');
  fails(@() englib.solve(K, f, [1; 1; 1]), 'englib:InvalidInput', 'sizes');
  fails(@() englib.solve(K, f, K \ f, 'limt', 1), 'englib:InvalidInput', 'an unknown option');
  r = englib.frequencies(K, eye(2), 'above', 0.1, 'avoid', [0.2 0.25]);
  expect(r.ok && abs(r.value(1) - 1/(2*pi)) < 1e-9, 'frequencies');
  r = englib.buckling([20 -10; -10 10], [4 -2; -2 2], 'factor', 2.5);
  expect(r.ok, 'buckling');

  W = 557e-6;                                   % an anonymous function keeps its variables
  stress = @(w, L) w*L^2/8/W;
  ranges = struct('w', [20e3 25e3], 'L', [5.8 6.2]);
  r = englib.within(stress, ranges, 'high', 235e6);
  expect(r.ok && isempty(r.counterexample), 'within');
  r = englib.within(stress, ranges, 'High', 200e6, 'strict', false);
  expect(~r.ok && strcmp(r.failure, 'Disproved') && r.counterexample.w == 25e3, 'counterexample');
  fails(@() englib.within(stress, ranges, 'high', 200e6), 'englib:Disproved', 'a false claim');
  fails(@() englib.within(stress, struct('w', 1), 'high', 1), 'englib:InvalidInput', 'no range');
  fails(@() englib.within('w*q', ranges, 'high', 1), 'englib:InvalidInput', 'an unknown name');
  fails(@() englib.within(stress, ranges), 'englib:InvalidInput', 'no limit');

  r = englib.root(@(x) x^2 - W, 'x', sqrt(W), [], 'unique', true);
  expect(r.ok, 'root with a function');
  fails(@() englib.root('x^2 - 2', 'x', [0 1]), 'englib:NotProven', 'root');
  r = englib.linprog([20 35 50], eye(3), [200 250 300], [1 1 1], 500);
  expect(r.ok && norm(r.value(:)' - [200 250 50]) < 1e-6, 'linprog');
  t = 0:0.05:1;
  r = englib.ivp('-k*y', 'y', t, exp(-t)', 'high', 1.1, 'parameters', struct('k', 1), ...
                 'startError', 1e-6);
  expect(r.ok, 'ivp');

  before = getenv('ENGLIB_PYTHON');
  back = onCleanup(@() setenv('ENGLIB_PYTHON', before));
  setenv('ENGLIB_PYTHON', fullfile(tempdir(), 'nowhere', 'python'));
  fails(@() englib.solve(K, f, K \ f), 'englib:CheckerMissing', 'no Python');
end

function files(folder)                          % made by a generator of random proofs
  lines = strsplit(strtrim(char(englib.internal.readbytes(fullfile(folder, 'expected.txt')))), ...
                   char(10));
  wrong = 0;
  for k = 1:numel(lines)
    word = strsplit(lines{k}, ' ');
    try
      englib.loadProof(fullfile(folder, word{1}), 'mode', 'stored');
      got = 'ok';
    catch err
      got = 'stale';
      if ~strcmp(err.identifier, 'englib:StaleProof'), got = err.identifier; end
    end
    if ~strcmp(got, word{2})
      wrong = wrong + 1;
      fprintf('%s: %s, expected %s\n', word{1}, got, word{2});
    end
  end
  fprintf('%d files, %d wrong\n', numel(lines), wrong);
  if wrong > 0, error('some files were read wrongly'); end
end

% --- Small tools -------------------------------------------------------------------------------

function x = input_(v)
  if ischar(v)
    words = {'NaN', 'Infinity', '-Infinity'};
    numbers = [NaN, Inf, -Inf];
    x = numbers(strcmp(v, words));
  else
    x = str2double(v.number);
  end
end

function yes = has(o, key)
  yes = any(strcmp(key, o.keys));
end

function v = field(o, key)
  v = o.values{strcmp(key, o.keys)};
end

function expect(ok, what)
  if ~ok, error('FAILED: %s', what); end
end

function fails(f, id, what)
  try
    f();
  catch err
    if strcmp(err.identifier, id), return, end
    error('FAILED: %s: the error is %s (%s), not %s', what, err.identifier, err.message, id);
  end
  error('FAILED: %s: no error, %s was expected', what, id);
end
