function r = ivp(equations, names, t, Y, varargin)
%IVP  Prove that the true solution of y' = F(t, y) stays near a computed path, within limits.
%   englib.ivp(equations, names, t, Y) checks the result [t, Y] of ode45, say.
%     equations  one text for each state, in a cell array: the right side of its equation, written
%                with t, the names of the states and the parameters. See englib.within for what a
%                formula may use.
%     names      the names of the states, in a cell array
%     t, Y       the times, and the states with one row for each time
%   For one state both can be plain texts. The proof follows the path step by step: use small steps.
%
%   Options
%     'low', 'high'  limits that the true solution keeps: one number, or one for each state
%     'parameters'   a struct that gives each parameter its value or its [lowest highest]
%     'startError'   how far the true start may be from the first row of Y (default 0)
%     'radius'       how far around the path the equations are bounded (default: 1 % of the
%                    greatest state)
%     'strict'       false: give the answer in place of an error if the claim is not proved
%
%   Example: the water level of a tank stays below 1.5 m
%     q = 0.05;
%     [t, h] = ode45(@(t, h) (q - 0.01*sqrt(2*9.81*h))/2, 0:5:600, 0.2, ...
%                    odeset('RelTol', 1e-10, 'AbsTol', 1e-12));
%     englib.ivp('(q - 0.01*sqrt(2*9.81*h))/2', 'h', t, h, 'high', 1.5, ...
%                'parameters', struct('q', q))
%
%   This function runs Python: see englib.solve, also for the error identifiers.
%
%   See also ode45, englib.within.
  if nargin < 4
    error('englib:InvalidInput', ...
          'englib.ivp needs the equations, the names of the states, t and Y');
  end
  option = englib.internal.options({'low', 'high', 'start_error', 'radius', 'parameters', ...
                                    'strict'}, varargin, 'englib.ivp');
  equations = cellstr(englib.internal.tochar(equations));
  names = cellstr(englib.internal.tochar(names));
  n = numel(names);
  if numel(equations) ~= n
    error('englib:InvalidInput', 'there are %d equations and %d names of states', ...
          numel(equations), n);
  end
  args = struct('equations', {equations(:)'}, 'names', {names(:)'}, ...
                't', {englib.internal.numbers(t, 't')}, ...
                'y', {englib.internal.matrixrows(Y, 'Y (one row for each time)', numel(t), n)});
  for f = {'low', 'high'}
    if isfield(option, f{1}) && ~isscalar(option.(f{1}))
      option.(f{1}) = englib.internal.numbers(option.(f{1}), ['the option ' f{1}], n);
    end
  end
  out = englib.internal.pythoncheck('ivp', args, option, nargout == 0);
  if nargout > 0, r = out; end
end
