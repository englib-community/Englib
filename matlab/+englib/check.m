function r = check(certificate)
%CHECK  Run the Englib checker on a certificate and look at the answer yourself.
%   r = englib.check(certificate) gives a struct with the fields
%     ok        true if the certificate is proved, false if the checker refuses it
%     kind      what sort of claim it is, such as 'noise-dose'
%     verdict   the checker's word for it, such as 'complies'
%     summary   what was proved, in words
%     error     why it was refused, often with a fix
%     evidence  what the proof assumes and you must check by other means (a cell array of texts)
%     file      the file that was checked, or ''
%   A refused certificate is not an error here. To stop at one, use englib.require, which takes
%   the same input: a struct, a file, a folder of stored proofs, or a cell array of these. For
%   several certificates r is a struct array, in the same order.
%
%   englib.check(certificate), without an output, prints one line for each answer.
%
%   Example
%     day = struct('kind', 'noise-dose', 'country', 'US', 'law', '29-cfr-1910-95', ...
%                  'periods', struct('level', {90 100}, 'hours', {4 2}));
%     r = englib.check(day);
%     if ~r.ok, disp(r.error), end
%
%   Error identifiers
%     englib:CheckerMissing  the checker is not installed or gave no clear answer: nothing is
%                            decided. Run englib.setup once.
%
%   See also englib.require, englib.setup.
  answers = englib.internal.answers(certificate);
  if nargout > 0
    r = answers;
    return
  end
  for k = 1:numel(answers)
    answers(k).what = strtrim([answers(k).kind, ' ', answers(k).file]);
  end
  englib.internal.finish(answers, false, true);
end
