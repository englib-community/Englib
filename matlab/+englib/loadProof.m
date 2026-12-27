function proof = loadProof(file, varargin)
%LOADPROOF  Read a stored proof about a function, to guard its calls.
%   A stored proof says that a function meets a claim for all inputs in given ranges. It was
%   searched and checked once, for example with englib.proved in Python, and stored in a file beside
%   your program. MATLAB then only has to check that each call is inside these ranges:
%
%     pump = englib.loadProof('englib_proofs/pump.json')      % shows the claim and the ranges
%     answer = pump.guard(@network);                          % your function of flow, vibration
%     y = answer(0.5, 0.2);                                   % runs network(0.5, 0.2)
%     y = answer(0.5, 0.4);                                   % error englib:OutsideProof
%
%   englib.loadProof(..., 'mode', 'check') runs the checker on the certificate that comes with the
%   proof: nothing in the files is trusted. This is the default.
%   englib.loadProof(..., 'mode', 'stored') does not run it: for a program in service, which then
%   trusts the files. Let a test check them: englib.require('englib_proofs').
%   Without this option, the environment variable ENGLIB_MODE gives the mode, if it is set.
%
%   englib.loadProof(..., 'subject', SHA) also refuses the file unless its subject is SHA. The
%   subject is a SHA-256 of all that was proved; see the property subject.
%
%   The result is an englib.Proof: see "help englib.Proof". It does not know which function you
%   guard: that this is the function of the proof is up to you.
%
%   Error identifiers
%     englib:StaleProof      the file is missing, damaged, edited, does not agree with its
%                            certificate, or has another subject: nothing is decided
%     englib:NotProven       the checker refuses the certificate
%     englib:CheckerMissing  the checker is not installed or gave no clear answer. Run
%                            englib.setup once.
%
%   See also englib.Proof, englib.require, englib.setup.
  file = englib.internal.tochar(file);
  if ~ischar(file)
    error('englib:InvalidInput', 'englib.loadProof: give the name of a file');
  end
  option = englib.internal.options({'mode', 'subject'}, varargin, 'englib.loadProof');
  if isfield(option, 'mode')
    mode = englib.internal.tochar(option.mode);
    source = 'the option mode';
  else
    mode = getenv('ENGLIB_MODE');
    source = 'the environment variable ENGLIB_MODE';
    % 'auto' is a mode of Python, which can search a proof again. Here it means 'check'.
    if isempty(mode) || strcmp(mode, 'auto'), mode = 'check'; end
  end
  if ~any(strcmp(mode, {'check', 'stored'}))
    error('englib:InvalidInput', '%s is ''check'' or ''stored''', source);
  end
  subject = '';
  if isfield(option, 'subject')
    subject = englib.internal.tochar(option.subject);
    if ~ischar(subject) || isempty(subject)
      error('englib:InvalidInput', 'the option subject is a text, the SHA-256 that you expect');
    end
  end
  [data, files] = englib.internal.readproof(file, subject);
  if strcmp(mode, 'check')
    r = englib.internal.runchecker(files);
    for k = find(~[r.ok])
      error('englib:NotProven', '%s is not proved: %s', files{k}, r(k).error);
    end
  end
  proof = englib.Proof(data);
end
