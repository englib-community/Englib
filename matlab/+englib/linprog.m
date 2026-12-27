function r = linprog(c, A, b, Aeq, beq, varargin)
%LINPROG  Prove that a plan is the cheapest one of a linear program.
%   The program is: minimise c'*x with A*x <= b, Aeq*x = beq and x >= 0. The arguments are those of
%   linprog; use [] for constraints that are missing. The only bounds are x >= 0: write other ones
%   as rows of A.
%
%   englib.linprog(c, A, b, Aeq, beq) solves it with scipy and proves that no plan is cheaper.
%   englib.linprog(c, A, b, Aeq, beq, 'result', x) proves it for your plan x, from linprog or glpk,
%   say.
%
%   Other options
%     'gap'     how much dearer than the cheapest plan it may be (default 0)
%     'strict'  false: give the answer in place of an error if the claim is not proved
%
%   r = englib.linprog(...) gives the answer as a struct (see englib.solve). r.value is the plan.
%
%   Example: three power plants at 20, 35 and 50 EUR/MWh, up to 200, 250 and 300 MW, give 500 MW
%     englib.linprog([20 35 50], eye(3), [200 250 300], [1 1 1], 500)
%
%   This function runs Python: see englib.solve, also for the error identifiers.
%
%   See also linprog, glpk, englib.solve.
  if nargin < 4, Aeq = []; beq = []; end
  if nargin < 5, beq = []; end
  option = englib.internal.options({'result', 'gap', 'strict'}, varargin, 'englib.linprog');
  n = numel(c);
  args = struct('c', {englib.internal.numbers(c, 'c')});
  if ~isempty(A)
    args.A_ub = englib.internal.matrixrows(A, 'A', [], n);
    args.b_ub = englib.internal.numbers(b, 'b', size(A, 1));
  end
  if ~isempty(Aeq)
    args.A_eq = englib.internal.matrixrows(Aeq, 'Aeq', [], n);
    args.b_eq = englib.internal.numbers(beq, 'beq', size(Aeq, 1));
  end
  if isfield(option, 'result')
    option.result = englib.internal.numbers(option.result, 'the option result', n);
  end
  out = englib.internal.pythoncheck('linprog', args, option, nargout == 0);
  if nargout > 0, r = out; end
end
