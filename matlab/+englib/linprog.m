function r = linprog(c, A, b, Aeq, beq, varargin)
%LINPROG  Prove that a plan is the cheapest: minimise c'*x with A*x <= b, Aeq*x = beq, x >= 0.
%   englib.linprog(c, A, b, Aeq, beq)               % Englib solves it (scipy) and checks
%   englib.linprog(c, A, b, Aeq, beq, 'result', x)  % your plan, from linprog(...) say
%   Use [] for missing constraints. The bounds are x >= 0 only: write other bounds as rows
%   of A. Options: 'result', 'gap' (how much dearer than the best it may be), 'strict'.
  args = struct('c', {num2cell(c(:)')});
  if ~isempty(A), args.A_ub = englib.rows(A); args.b_ub = num2cell(b(:)'); end
  if nargin >= 5 && ~isempty(Aeq), args.A_eq = englib.rows(Aeq); args.b_eq = num2cell(beq(:)'); end
  [args, strict] = englib.options(args, varargin);
  if isfield(args, 'result'), args.result = num2cell(args.result(:)'); end
  out = englib.call('linprog', args, strict);
  if nargout == 0, englib.show(out); else, r = out; end
end
