function r = within(formula, ranges, varargin)
%WITHIN  Prove that a design formula stays within limits for all inputs in their ranges.
%   englib.within(formula, ranges, 'high', b) proves formula <= b for all inputs, 'low', a proves
%   formula >= a, and both can be given.
%
%   formula  an anonymous function, @(w, L) w*L^2/8/557e-6, or its text, 'w*L^2/8/557e-6'. It may
%            use + - * / ^ (also .* ./ .^), parentheses, pi, sqrt, exp, log, log10, sin, cos, tan,
%            atan, asin, acos, abs, min(a, b) and max(a, b).
%   ranges   a struct with a field for each input: [lowest highest], or one value. The variables
%            that an anonymous function has kept from the workspace count as values.
%
%   Example: the bending stress of a beam IPE 300 is at most 235 MPa, for a load from 20 to
%   25 kN/m and a span from 5.8 to 6.2 m
%     W = 557e-6;                                       % m^3
%     stress = @(w, L) w*L^2/8/W;                       % Pa
%     ranges = struct('w', [20e3 25e3], 'L', [5.8 6.2]);
%     englib.within(stress, ranges, 'high', 235e6)
%
%   If the claim is false the error is englib:Disproved, and its message gives inputs that break
%   the limit. The option 'strict', false gives the answer in place of an error, as a struct with
%   the fields of englib.solve and counterexample (a struct with these inputs, or []).
%
%   The formula is proved in exact arithmetic: the rounding of the program that computes it is not
%   covered. This function runs Python: see englib.solve, also for the error identifiers.
%
%   See also englib.root, englib.solve, englib.loadProof.
  if nargin < 2
    error('englib:InvalidInput', 'englib.within needs a formula, the ranges and a limit');
  end
  option = englib.internal.options({'low', 'high', 'split', 'strict'}, varargin, 'englib.within');
  if ~isfield(option, 'low') && ~isfield(option, 'high')
    error('englib:InvalidInput', 'englib.within needs a limit: ''low'', ''high'' or both');
  end
  [text, values] = englib.internal.formulatext(formula, ranges);
  args = struct('formula', text, 'ranges', values);
  out = englib.internal.pythoncheck('within', args, option, nargout == 0);
  if nargout > 0, r = out; end
end
