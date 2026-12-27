function yes = filethere(path)
%FILETHERE  Whether there is a file with this name (not a folder).
%   MATLAB R2026b on Linux says with EXIST that a file .tar.xz is not there; DIR finds it.
  yes = exist(path, 'file') == 2;
  if ~yes && ~any(path == '*')
    d = dir(path);
    yes = numel(d) == 1 && ~d.isdir;
  end
end
