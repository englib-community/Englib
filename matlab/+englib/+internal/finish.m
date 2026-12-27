function r = finish(r, strict, print)
%FINISH  End a check (internal): raise its failure if STRICT, and PRINT one line for each answer.
  for k = 1:numel(r)
    if ~r(k).ok && strict
      id = 'englib:NotProven';
      if isfield(r, 'failure') && strcmp(r(k).failure, 'Disproved'), id = 'englib:Disproved'; end
      error(id, '%s: %s', r(k).what, r(k).error);
    end
    if print && r(k).ok
      fprintf('PROVED      %s: %s\n', r(k).what, r(k).summary);
    elseif print
      fprintf('NOT PROVED  %s: %s\n', r(k).what, r(k).error);
    end
  end
end
