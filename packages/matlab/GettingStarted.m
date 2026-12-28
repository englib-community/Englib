%% Englib: calculations with a proof
% Englib checks engineering calculations. Your program computes as usual; a small checker, whose
% answers rest on proofs in the Lean theorem prover, then accepts the result or says what is wrong.
% This page needs no Python and no other toolbox.

%% 1. Download the checker, once
% The toolbox holds no programs. This function downloads the checker of this release from GitHub
% and compares its SHA-256 with the one written in the toolbox. See "help englib.setup".
englib.setup

%% 2. Check a steel beam
% An IPE 300 beam of 6 m carries 20 N/mm. The limits are 235 N/mm^2 for the stress and 30 mm for
% the deflection. Use N and mm everywhere. The field "kind" says which check to use; the list of
% the 484 kinds is at https://englib-community.github.io/Englib/certificate-kinds.html
beam = struct('kind', 'beam', 'support', 'simple', 'profile', 'IPE 300', ...
              'span', 6000, 'uniform', 20, 'point', 0, 'modulus', 210000, ...
              'stress', 235, 'deflection', 30);
r = englib.check(beam);
r.ok
r.summary

%% 3. Make it too weak
% The answer says what is wrong, and often how to repair it.
beam.profile = 'IPE 200';
r = englib.check(beam);
r.error

%% 4. In your own scripts
% englib.require stops with the error englib:NotProven unless the claim is proved:
%   englib.require(beam)

%% 5. Guard a function with a stored proof
% The file pump.json says for which inputs a small neural network was proved to give the right
% answer. The guarded function runs only for these inputs.
folder = fullfile(fileparts(which('englib_test')), '..', 'stored-proofs');
pump = englib.loadProof(fullfile(folder, 'pump.json'), 'mode', 'stored')
% answer = pump.guard(@network);
% answer(0.5, 0.2)
% See the example guarded_pump.m.

%% Check ordinary results in one line
% These functions also need Python with: pip install "englib-cert[numpy,check]"
%
%   x = K \ f;
%   englib.solve(K, f, x, 'limit', 0.018)
%   englib.within(@(w, L) w*L^2/8/557e-6, struct('w', [20e3 25e3], 'L', [5.8 6.2]), 'high', 235e6)

%% Learn more
% "help englib" lists all functions. The documentation is at
% https://englib-community.github.io/Englib/ (the page "Englib in MATLAB" starts here)
