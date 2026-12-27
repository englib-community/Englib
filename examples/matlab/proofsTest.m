function tests = proofsTest
% The proofs of a project as tests of matlab.unittest: copy this file and change the names.
%
%   results = runtests('proofsTest')         in MATLAB, from this folder
%
% Octave has no matlab.unittest; there, call englib.require in a script.
  tests = functiontests(localfunctions);
end

function testStoredProof(testCase) %#ok<*INUSD>
  % The checker proves the stored proof again. A folder name does this for all its proofs.
  englib.require(sample('pump.json'));
end

function testNoiseOfOneDay(testCase)
  day = struct('kind', 'noise-dose', 'country', 'US', 'law', '29-cfr-1910-95', ...
               'periods', struct('level', {90 95}, 'hours', {4 2}));
  englib.require(day);
  day.periods(2).hours = 5;
  verifyError(testCase, @() englib.require(day), 'englib:NotProven');
end

function testCallOutside(testCase)
  pump = englib.loadProof(sample('pump.json'), 'mode', 'stored');
  answer = pump.guard(@(flow, vibration) flow + vibration);
  verifyEqual(testCase, answer(0.5, 0.25), single(0.75));
  verifyError(testCase, @() answer(0.5, 0.4), 'englib:OutsideProof');
end

function file = sample(name)
  file = fullfile(fileparts(mfilename('fullpath')), '..', 'stored-proofs', name);
end
