function r = buckling(K, KG, varargin)
%BUCKLING  Prove stability up to a load factor; locate the buckling factors.
%   At load factor mu the stiffness is K - mu*KG.
%   englib.buckling(K, KG)                     % stable just below the first factor
%   englib.buckling(K, KG, 'factor', 2.5)      % stable for every factor up to 2.5
%   Options: 'count' (factors to locate), 'shapes', 'required', 'strict'.
  args = struct('K', {englib.rows(K)}, 'KG', {englib.rows(KG)});
  [args, strict] = englib.options(args, varargin);
  if isfield(args, 'count'), args.count = sprintf('%d', args.count); end
  out = englib.call('buckling', args, strict);
  if nargout == 0, englib.show(out); else, r = out; end
end
