function r = solve(K, f, x, varargin)
%SOLVE  Prove that x is close to the exact solution of K*u = f, and within limits.
%   englib.solve(K, f, x) checks a solution that you computed as usual, x = K\f. It proves how far
%   x is from the exact solution u at most, and prints this in one line. If that cannot be proved
%   it raises an error.
%
%   englib.solve(K, f, x, 'limit', m) also proves that abs(u(i)) <= m for each i. m is one number,
%   or a vector with one for each unknown.
%
%   r = englib.solve(...) gives the answer as a struct, without printing, with the fields
%     ok, what, summary   whether it is proved, the claim, and what was proved, in words
%     error               why it was not proved
%     evidence            what the proof assumes and you must check by other means
%     value               the numbers that were checked, here x
%   englib.solve(..., 'strict', false) gives this answer in place of an error if the claim is not
%   proved.
%
%   Example: a building of three storeys, 40 MN/m each, under wind
%     K = 40e6 * [2 -1 0; -1 2 -1; 0 -1 1];
%     f = [50e3; 100e3; 150e3];
%     x = K \ f;
%     englib.solve(K, f, x, 'limit', 0.018)       % every floor moves at most 18 mm
%
%   A double counts as the decimal that MATLAB would print with all digits: 0.1 is exactly 1/10.
%   What is proved is about these numbers, not about whether K and f describe the real structure.
%
%   This function runs Python with numpy and scipy (pip install "englib-cert[numpy,check]"). Set
%   the environment variable ENGLIB_PYTHON to choose the Python.
%
%   Error identifiers (the same for all checks of this package)
%     englib:NotProven       the claim was not proved; it may still be true
%     englib:Disproved       the claim is false: the message says for which inputs
%     englib:CheckerMissing  Python or the checker gave no answer: nothing is decided
%     englib:InvalidInput    the call itself is wrong
%
%   See also mldivide, englib.frequencies, englib.buckling, englib.within.
  if nargin < 3, x = K \ f; end
  option = englib.internal.options({'limit', 'strict'}, varargin, 'englib.solve');
  n = size(K, 1);
  args = struct('K', {englib.internal.matrixrows(K, 'K', [], n)}, ...
                'f', {englib.internal.numbers(f, 'f', n)}, ...
                'x', {englib.internal.numbers(x, 'x', n)});
  if isfield(option, 'limit')
    option.limit = englib.internal.numbers(option.limit, 'the option limit');
    if ~any(numel(option.limit) == [1 n])
      error('englib:InvalidInput', 'the option limit is one number, or one for each unknown');
    end
  end
  out = englib.internal.pythoncheck('solve', args, option, nargout == 0);
  if nargout > 0, r = out; end
end
