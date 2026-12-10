% Englib in daily use from MATLAB or Octave: check ordinary results in one line each.
%
% Run from this folder:  octave --no-gui daily_usage.m   (or "daily_usage" in MATLAB)
% Needs Englib built (lake build) and Python 3 with numpy and scipy. The data are invented,
% but typical. Each check has a case that is proved and one that is refused.

addpath(fullfile(fileparts(mfilename('fullpath')), '..', '..', 'matlab'));
cases = {};   % {name, expected to be proved, answer}

% 1. A three-storey frame under wind: storey stiffness 40 MN/m, floor loads 50, 100, 150 kN.
k = 40e6;
K = k * [2 -1 0; -1 2 -1; 0 -1 1];
f = [50e3; 100e3; 150e3];
u = K \ f;                                  % the ordinary calculation
H = 9;                                      % building height, m
cases(end+1, :) = {'frame: every floor moves at most H/500 = 18 mm', true, ...
  englib.solve(K, f, u, 'limit', H/500, 'strict', false)};
cases(end+1, :) = {'frame: every floor moves at most H/600 = 15 mm (top: 17.5 mm)', false, ...
  englib.solve(K, f, u, 'limit', H/600, 'strict', false)};

% 2. The same frame: natural frequencies, floor masses 30, 30 and 20 t.
M = diag([30e3 30e3 20e3]);
cases(end+1, :) = {'frame: all frequencies above 2 Hz, none in a fan''s 4.5-5.5 Hz', true, ...
  englib.frequencies(K, M, 'above', 2, 'avoid', [4.5 5.5], 'strict', false)};
cases(end+1, :) = {'frame: none in 7.5-8.0 Hz (the second is at 7.81 Hz)', false, ...
  englib.frequencies(K, M, 'count', 0, 'avoid', [7.5 8.0], 'strict', false)};

% 3. A steel beam, IPE 300 (W = 557 cm3): bending stress w L^2 / 8 / W, limit 235 MPa.
stress = 'w*L^2/8/557e-6';
cases(end+1, :) = {'beam: stress at most 235 MPa for w 20-25 kN/m, L 5.8-6.2 m', true, ...
  englib.within(stress, struct('w', [20e3 25e3], 'L', [5.8 6.2]), 'high', 235e6, ...
                'strict', false)};
cases(end+1, :) = {'beam: the same with spans up to 6.6 m (244 MPa at worst)', false, ...
  englib.within(stress, struct('w', [20e3 25e3], 'L', [5.8 6.6]), 'high', 235e6, ...
                'strict', false)};
% The same beam must not sag too much: mid-span deflection / span = 5 w L^3 / (384 E I),
% steel E = 210 GPa, I = 8356 cm4. Below span/200, but not below span/250.
sag = '5*w*L^3/(384*210e9*8356e-8)';
cases(end+1, :) = {'beam: sag at most span/200', true, ...
  englib.within(sag, struct('w', [20e3 25e3], 'L', [5.8 6.2]), 'high', 1/200, ...
                'strict', false)};
cases(end+1, :) = {'beam: sag at most span/250 (strong enough, but too flexible)', false, ...
  englib.within(sag, struct('w', [20e3 25e3], 'L', [5.8 6.2]), 'high', 1/250, ...
                'strict', false)};

% A steel column, HEB 200 (weak axis, I = 2003 cm4), pinned at both ends, load P 1.0-1.2 MN:
% Euler's buckling load pi^2 E I / L^2 must be at least 2.5 times the load. pi is taken as
% 3.14159, a little low, which errs on the safe side.
margin = '3.14159^2*210e9*2003e-8/L^2/P';
cases(end+1, :) = {'column: buckling load at least 2.5 times the load, height 3-3.5 m', true, ...
  englib.within(margin, struct('P', [1.0e6 1.2e6], 'L', [3.0 3.5]), 'low', 2.5, ...
                'strict', false)};
cases(end+1, :) = {'column: the same up to 4.5 m (only 1.7 times)', false, ...
  englib.within(margin, struct('P', [1.0e6 1.2e6], 'L', [3.0 4.5]), 'low', 2.5, ...
                'strict', false)};

% 4. Pipe friction: Colebrook's equation, solved by fzero.
pipe = struct('eps', 0.045e-3, 'D', 0.2, 'Re', 2e5);
colebrook = '1/sqrt(lam) + 2*log10(eps/(3.7*D) + 2.51/(Re*sqrt(lam)))';
lam = fzero(@(l) 1/sqrt(l) + 2*log10(pipe.eps/(3.7*pipe.D) + 2.51/(pipe.Re*sqrt(l))), ...
            [0.005 0.1]);
swameeJain = 0.25 / log10(pipe.eps/(3.7*pipe.D) + 5.74/pipe.Re^0.9)^2;
cases(end+1, :) = {sprintf('pipe: fzero''s %.6f solves Colebrook (only solution)', lam), ...
  true, englib.root(colebrook, 'lam', lam, pipe, 'unique', true, 'strict', false)};
cases(end+1, :) = {sprintf('pipe: Swamee-Jain''s %.6f solves Colebrook', swameeJain), ...
  false, englib.root(colebrook, 'lam', swameeJain, pipe, 'strict', false)};
% Head lost along 500 m of that pipe (Darcy-Weisbach), friction factor 0.016-0.019; the pump
% gives 7 m. Enough up to 1.6 m/s, not up to 2 m/s.
headLoss = 'lam*500/0.2*v^2/(2*9.81)';
cases(end+1, :) = {'pipe: head loss at most 7 m for speeds up to 1.6 m/s', true, ...
  englib.within(headLoss, struct('lam', [0.016 0.019], 'v', [1.0 1.6]), 'high', 7, ...
                'strict', false)};
cases(end+1, :) = {'pipe: the same up to 2 m/s', false, ...
  englib.within(headLoss, struct('lam', [0.016 0.019], 'v', [1.0 2.0]), 'high', 7, ...
                'strict', false)};

% 5. Power dispatch: plants at 20, 35, 50 EUR/MWh, up to 200, 250, 300 MW; demand 500 MW.
c = [20 35 50];
cases(end+1, :) = {'dispatch: the cheapest plan', true, ...
  englib.linprog(c, eye(3), [200 250 300], [1 1 1], 500, 'strict', false)};
cases(end+1, :) = {'dispatch: a hand-made plan (200, 0, 300 MW) is the cheapest', false, ...
  englib.linprog(c, eye(3), [200 250 300], [1 1 1], 500, 'result', [200 0 300], ...
                 'strict', false)};

% 6. A water tank: area 2 m2, outlet 0.01 m2, inflow q, level 0.2 m at first, overflow 1.5 m.
opts = odeset('RelTol', 1e-10, 'AbsTol', 1e-12);
for q = [0.05 0.06]
  [t, h] = ode45(@(t, h) (q - 0.01*sqrt(2*9.81*h))/2, 0:5:600, 0.2, opts);
  cases(end+1, :) = {sprintf('tank: inflow %.0f L/s, level below 1.5 m (computed top %.3f m)', ...
    q*1000, max(h)), q < 0.055, englib.ivp('(q - 0.01*sqrt(2*9.81*h))/2', 'h', t, h, ...
    'high', 1.5, 'parameters', struct('q', q), 'strict', false)};
end

% The outcomes.
bad = 0;
for i = 1:size(cases, 1)
  [name, expect, r] = cases{i, :};
  if r.ok, word = 'PROVED    '; msg = r.summary; else, word = 'NOT PROVED'; msg = r.error; end
  fprintf('%s %s\n           %s\n', word, name, msg);
  bad = bad + (r.ok ~= expect);
end

% Strict use: an unproved claim stops the script with the error englib:NotProven.
try
  englib.solve(K, f, u, 'limit', H/600);
  bad = bad + 1;
catch err
  fprintf('\nas expected, a strict check stops with %s\n', err.identifier);
end
if bad == 0, disp('all results as expected'); else, error('%d unexpected results', bad); end
