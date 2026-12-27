% Englib: calculations with a proof, from MATLAB and Octave
%
% Start here
%   englib.setup        - Download the checker, once
%   englib.require      - Stop with an error unless a certificate is proved
%   englib.check        - Run the checker and look at the answer yourself
%   englib.loadProof    - Read a stored proof about a function, to guard its calls
%   englib.Proof        - What was proved, and for which inputs
%
% Checks of ordinary results in one line (they run Python with numpy and scipy)
%   englib.solve        - The solution x = K\f of a linear system
%   englib.frequencies  - Natural frequencies, from K and M
%   englib.buckling     - Stability up to a load factor
%   englib.within       - A design formula within limits, for all inputs in their ranges
%   englib.root         - The solution of an equation, from fzero
%   englib.linprog      - The cheapest plan of a linear program
%   englib.ivp          - The solution of a differential equation, from ode45
%
% Errors have the identifiers englib:NotProven, englib:Disproved, englib:OutsideProof,
% englib:StaleProof, englib:CheckerMissing and englib:InvalidInput.
%
% A proof is about the stated model and numbers, not about the safety of a real object.
% https://englib-community.github.io/Englib/other-languages.html
