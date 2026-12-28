function yes = filethere(path)
%FILETHERE  Whether there is a file with this name (not a folder).
  yes = exist(path, 'file') == 2;
end
