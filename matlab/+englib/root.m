function r = root(formula, unknown, x, ranges, varargin)
%ROOT  Prove that the equation formula = 0 has a solution near a computed one.
%   englib.root(formula, unknown, x) checks the result x of fzero, say: it proves that there is a
%   solution from x*(1 - 1e-6) to x*(1 + 1e-6). unknown is the name of the variable, a text. With
%   x = [low high] it proves that there is a solution in this range.
%
%   englib.root(formula, unknown, x, ranges) is for a formula with other inputs too. ranges is a
%   struct that gives each its value or its [lowest highest]. The formula is a text or an anonymous
%   function: see englib.within.
%
%   Options, after ranges (write [] if there are none)
%     'unique'  true: also prove that it is the only solution there
%     'rel'     how much x is widened on both sides (default 1e-6)
%     'strict'  false: give the answer in place of an error if the claim is not proved
%
%   Example: the friction factor of a pipe, by the equation of Colebrook
%     pipe = struct('eps', 0.045e-3, 'D', 0.2, 'Re', 2e5);
%     formula = '1/sqrt(lam) + 2*log10(eps/(3.7*D) + 2.51/(Re*sqrt(lam)))';
%     englib.root(formula, 'lam', 0.0168, pipe, 'rel', 0.01, 'unique', true)
%
%   This function runs Python: see englib.solve, also for the error identifiers.
%
%   See also fzero, englib.within.
  if nargin < 3
    error('englib:InvalidInput', 'englib.root needs a formula, the name of its unknown and x');
  end
  if nargin < 4 || isempty(ranges), ranges = struct(); end
  unknown = englib.internal.tochar(unknown);
  if ~ischar(unknown) || ~isnumeric(x) || ~any(numel(x) == [1 2])
    error('englib:InvalidInput', ['englib.root: the unknown is a name, such as ''lam'', and x ' ...
          'one number or [low high]']);
  end
  option = englib.internal.options({'rel', 'unique', 'strict'}, varargin, 'englib.root');
  if isfield(option, 'unique'), option.unique = logical(option.unique); end
  if isa(formula, 'function_handle')
    ranges.(unknown) = x;
    [formula, ranges] = englib.internal.formulatext(formula, ranges);
    ranges = rmfield(ranges, unknown);
  end
  args = struct('formula', englib.internal.formulatext(formula, ranges), 'unknown', unknown, ...
                'x', x, 'ranges', ranges);
  out = englib.internal.pythoncheck('root', args, option, nargout == 0);
  if nargout > 0, r = out; end
end
