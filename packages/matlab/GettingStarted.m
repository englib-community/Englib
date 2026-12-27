%% Englib: calculations with a proof
% Englib checks engineering calculations. Your program computes as usual; a small checker, whose
% answers rest on proofs in the Lean theorem prover, then accepts the result or says what is wrong.

%% Download the checker, once
% The toolbox holds no programs. This function downloads the checker of this release from GitHub
% and compares its SHA-256 with the one written in the toolbox. See "help englib.setup".
englib.setup

%% Check a result
% A day of work with noise: four hours at 90 dB(A) and two at 95 dB(A), under US law 29 CFR 1910.95.
% Nothing happens if the certificate is proved; otherwise the error englib:NotProven says why.
day = struct('kind', 'noise-dose', 'country', 'US', 'law', '29-cfr-1910-95', ...
             'periods', struct('level', {90 95}, 'hours', {4 2}));
englib.require(day)

%% Guard a function with a stored proof
% The file pump.json says for which inputs a small neural network was proved to give the right
% answer. The guarded function runs only for these inputs.
folder = fullfile(fileparts(which('englib_test')), '..', 'stored-proofs');
pump = englib.loadProof(fullfile(folder, 'pump.json'), 'mode', 'stored')
% answer = pump.guard(@network);
% answer(0.5, 0.2)
% See the example guarded_pump.m.

%% Check ordinary results in one line
% These functions also need Python with: pip install "englib-cert[numpy]"
%
%   x = K \ f;
%   englib.solve(K, f, x, 'limit', 0.018)
%   englib.within(@(w, L) w*L^2/8/557e-6, struct('w', [20e3 25e3], 'L', [5.8 6.2]), 'high', 235e6)

%% Learn more
% "help englib" lists all functions. The documentation is at
% https://englib-community.github.io/Englib/
