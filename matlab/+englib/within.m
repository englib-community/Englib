function r = within(formula, ranges, varargin)
%WITHIN  Prove that a formula stays within limits for every input in its range.
%   englib.within('w*L^2/8/557e-6', struct('w', [20e3 25e3], 'L', [5.8 6.2]), 'high', 235e6)
%   The formula is text: + - * / ^ (also .* ./ .^), parentheses, pi, sqrt, exp, log, log10,
%   sin, cos, tan, atan, asin, acos, abs, min(a, b), max(a, b). Each input is a field of RANGES: [lowest highest], or
%   one value. Options: 'low', 'high', 'strict'.
  args = struct('formula', formula, 'ranges', ranges);
  [args, strict] = englib.options(args, varargin);
  out = englib.call('within', args, strict);
  if nargout == 0, englib.show(out); else, r = out; end
end
