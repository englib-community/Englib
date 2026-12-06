function r = ivp(equations, names, t, Y, varargin)
%IVP  Prove that the true solution of y' = F(t, y) stays near a computed path, within limits.
%   [t, Y] = ode45(@(t, h) (0.05 - 0.01*sqrt(2*9.81*h))/2, 0:10:600, 0.2);
%   englib.ivp({'(q - 0.01*sqrt(2*9.81*h))/2'}, {'h'}, t, Y, 'high', 1.5, ...
%              'parameters', struct('q', 0.05))
%   EQUATIONS: one text formula per state, in the state NAMES, t and the parameters. Y has
%   one row per time. Options: 'low', 'high' (one per state), 'start_error', 'radius',
%   'parameters' (a struct of [lowest highest] or values), 'strict'. Use small time steps.
  if ischar(equations), equations = {equations}; end
  if ischar(names), names = {names}; end
  args = struct('equations', {equations}, 'names', {names}, 't', {num2cell(t(:)')}, ...
                'y', {englib.rows(Y)});
  [args, strict] = englib.options(args, varargin);
  for k = {'low', 'high'}
    if isfield(args, k{1}), args.(k{1}) = num2cell(args.(k{1})(:)'); end
  end
  out = englib.call('ivp', args, strict);
  if nargout == 0, englib.show(out); else, r = out; end
end
