function r = require(certificate, varargin)
%REQUIRE  Stop with an error unless a certificate is proved.
%   englib.require(certificate) runs the Englib checker. Nothing happens if the certificate is
%   proved; otherwise it raises the error englib:NotProven, which says why. The certificate is
%     * a struct, with the fields that docs/certificate-kinds.md gives for its kind, or
%     * the name of a file that holds one ('results/beam.cert.json').
%   It can also be a stored proof ('englib_proofs/pump.json', see englib.loadProof), a folder of
%   stored proofs ('englib_proofs'), or a cell array of any of these.
%
%   r = englib.require(certificate) also gives the answer, with the fields of englib.check.
%
%   Some certificates prove bad news, such as 'ALARM' or 'mechanism': the certificate is right, and
%   something is wrong with what it is about, or not decided (docs/verdicts.json has them all). They
%   are an error too, unless you say which verdict you expect:
%     englib.require(certificate, 'verdict', 'mechanism')
%   With this option any other verdict is an error.
%
%   Numbers. A number is written in the certificate as the shortest decimal that gives the same
%   double, and the checker reads this decimal exactly: 0.1 is 1/10. Write other fractions as text,
%   '1/3'. A vector is a list of numbers and a matrix a list of rows; a list of objects is a struct
%   array; a list of one item needs braces, {x}.
%
%   Example: four hours at 90 dB(A) and two at 95 dB(A), under US law 29 CFR 1910.95
%     day = struct('kind', 'noise-dose', 'country', 'US', 'law', '29-cfr-1910-95', ...
%                  'periods', struct('level', {90 95}, 'hours', {4 2}));
%     englib.require(day)
%
%   Example: all stored proofs of a project, as a test of matlab.unittest
%     function testProofs(testCase)
%       englib.require('englib_proofs');
%     end
%
%   Error identifiers
%     englib:NotProven       the checker refused it; the claim may still be true
%     englib:CheckerMissing  the checker is not installed or gave no clear answer: nothing is
%                            decided. Run englib.setup once.
%     englib:StaleProof      a stored proof is missing, damaged or edited
%     englib:InvalidInput    the call itself is wrong
%
%   A proved certificate means that the stated model and data meet the check of its kind, not that
%   a real object is safe.
%
%   See also englib.check, englib.loadProof, englib.setup.
  option = englib.internal.options({'verdict'}, varargin, 'englib.require');
  answers = englib.internal.answers(certificate);
  badNews = {'ALARM', 'ambiguous', 'k-bounded', 'mechanism', 'passive-with-shortage', ...
             'cannot-balance', 'no-shakedown', 'supercritical', 'unsat-over-reals', ...
             'requirement-violated', 'infeasible', 'limits-in-conflict', ...
             'hypothesis-rejected', ...
             'probability-too-high'};                                                       % those of docs/verdicts.json
  for k = 1:numel(answers)
    a = answers(k);
    what = a.kind;
    if ~isempty(a.file), what = [a.file ' (' a.kind ')']; end
    if ~a.ok
      error('englib:NotProven', '%s is not proved: %s', what, a.error);
    elseif isfield(option, 'verdict') && ~strcmp(a.verdict, option.verdict)
      error('englib:NotProven', '%s: the verdict is ''%s'', and ''%s'' was expected. %s', what, ...
            a.verdict, char(option.verdict), a.summary);
    elseif ~isfield(option, 'verdict') && any(strcmp(a.verdict, badNews))
      error('englib:NotProven', ['%s: the certificate is right, and its verdict is ''%s''. %s ' ...
            '(If this is what you expect, add ''verdict'', ''%s'')'], what, a.verdict, a.summary, ...
            a.verdict);
    end
  end
  if nargout > 0, r = answers; end
end
