function guarded_pump()
% A small neural network watches a pump. It was proved once, with Python, that for a flow from 0 to
% 1 and a vibration from 0 to 0.3 it never raises the alarm; the proof is stored in
% ../stored-proofs/pump.json. Here it guards the network: a call outside these ranges is refused,
% because nothing is proved there. See docs/other-languages.md.
%
%   guarded_pump                             in MATLAB or Octave, from this folder
%   octave --no-gui --eval guarded_pump      from a shell
%
% Inside the ranges the answer is proved for this network as it runs in single precision; that the
% network is an accurate model of the pump is another question. See DISCLAIMER.md.

  here = fileparts(mfilename('fullpath'));
  source = fullfile(here, '..', '..', 'matlab');
  if exist(source, 'dir') == 7, addpath(source); end      % not needed once Englib is installed

  % 'stored' trusts the files. Without this option, loadProof runs the checker on them once.
  pump = englib.loadProof(fullfile(here, '..', 'stored-proofs', 'pump.json'), 'mode', 'stored');
  answer = pump.guard(@network);

  [normal, alarm] = answer(0.5, 0.2);
  fprintf('%s: %g > %g\n', pump.claim, normal, alarm);
  try
    answer(0.5, 0.4);
    error('the call outside was not refused');
  catch err
    if ~strcmp(err.identifier, 'englib:OutsideProof'), rethrow(err); end
    disp(err.message);
  end
end

% The guard gives it numbers of class single, so it computes in single. Each product and sum is
% written out: a matrix product may round differently from what the proof assumes.
function [normal, alarm] = network(flow, vibration)
  a = max(0, 2*flow - vibration + 0.5);
  b = max(0, -flow + 3*vibration - 0.25);
  normal = -a + 0.5*b + 3.5;
  alarm = a + 2*b - 2;
end
