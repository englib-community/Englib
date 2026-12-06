function show(r)
%SHOW  Print one Englib answer on one line (internal).
  if r.ok
    fprintf('PROVED     %s: %s\n', r.what, r.summary);
  else
    fprintf('NOT PROVED %s: %s\n', r.what, r.error);
  end
end
