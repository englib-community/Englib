function r = root(formula, unknown, x, ranges, varargin)
%ROOT  Prove that formula = 0 has a solution near X (or in the range X = [low high]).
%   lam = fzero(@(l) colebrook(l), [0.005 0.1]);
%   englib.root('1/sqrt(lam) + 2*log10(eps/(3.7*D) + 2.51/(Re*sqrt(lam)))', 'lam', lam, ...
%               struct('eps', 0.045e-3, 'D', 0.2, 'Re', 2e5), 'unique', true)
%   A single X is widened by 'rel' (default 1e-6) on both sides. Options: 'rel', 'unique'
%   (true: also the only solution there), 'strict'.
  if nargin < 4 || isempty(ranges), ranges = struct(); end
  args = struct('formula', formula, 'unknown', unknown, 'x', x, 'ranges', ranges);
  [args, strict] = englib.options(args, varargin);
  out = englib.call('root', args, strict);
  if nargout == 0, englib.show(out); else, r = out; end
end
