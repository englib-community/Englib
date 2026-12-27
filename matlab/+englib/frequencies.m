function r = frequencies(K, M, varargin)
%FREQUENCIES  Prove where the natural frequencies of M*x'' + K*x = 0 are, in Hz.
%   englib.frequencies(K, M) computes the first three frequencies and proves that each is within
%   1e-6 (relative) of the computed value. Use consistent units, such as N/m and kg.
%
%   englib.frequencies(K, M, 'above', 2) also proves that all frequencies are above 2 Hz.
%   englib.frequencies(K, M, 'avoid', [4.5 5.5]) also proves that none is from 4.5 to 5.5 Hz.
%   A matrix gives one band in each row.
%
%   Other options
%     'count'   how many frequencies to locate (default 3; 0 for none)
%     'shapes'  true: also check the mode shapes
%     'strict'  false: give the answer in place of an error if the claim is not proved
%
%   r = englib.frequencies(...) gives the answer as a struct (see englib.solve). r.value holds all
%   computed frequencies.
%
%   Example: the frequencies of a building, away from those of a fan
%     K = 40e6 * [2 -1 0; -1 2 -1; 0 -1 1];
%     M = diag([30e3 30e3 20e3]);
%     englib.frequencies(K, M, 'above', 2, 'avoid', [4.5 5.5])
%
%   This function runs Python: see englib.solve, also for the error identifiers.
%
%   See also eig, englib.solve, englib.buckling.
  option = englib.internal.options({'count', 'above', 'avoid', 'shapes', 'strict'}, varargin, ...
                                   'englib.frequencies');
  n = size(K, 1);
  args = struct('K', {englib.internal.matrixrows(K, 'K', [], n)}, ...
                'M', {englib.internal.matrixrows(M, 'M', n, n)});
  if isfield(option, 'avoid')
    option.avoid = englib.internal.matrixrows(option.avoid, ...
        'the option avoid (one band [low high] in each row)', [], 2);
  end
  if isfield(option, 'shapes'), option.shapes = logical(option.shapes); end
  out = englib.internal.pythoncheck('frequencies', args, option, nargout == 0);
  if nargout > 0, r = out; end
end
