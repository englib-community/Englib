function r = solve(K, f, x, varargin)
%SOLVE  Prove that X is close to the exact solution of K*u = f.
%   englib.solve(K, f, x)                     % x = K\f, computed as usual
%   englib.solve(K, f, x, 'limit', 0.018)     % and every |u_i| is at most 0.018
%   r = englib.solve(..., 'strict', false)    % return the answer instead of an error
%
%   Without 'strict', false, an unproved claim raises the error englib:NotProven. With no
%   output, prints one line. The answer R has fields ok, what, summary, error, evidence.
  args = struct('K', {englib.rows(K)}, 'f', {num2cell(f(:)')}, 'x', {num2cell(x(:)')});
  [args, strict] = englib.options(args, varargin);
  if isfield(args, 'limit'), args.limit = num2cell(args.limit(:)'); end
  out = englib.call('solve', args, strict);
  if nargout == 0, englib.show(out); else, r = out; end
end
