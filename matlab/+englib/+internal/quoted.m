function s = quoted(s)
%QUOTED  A text as one argument of a system command (internal).
  if ispc
    s = ['"' s '"'];                            % a file name cannot hold a quote on Windows
  else
    s = ['''' strrep(s, '''', '''\''''') ''''];
  end
end
