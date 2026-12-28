function yes = filethere(path)
%FILETHERE  Whether there is a file with this name (not a folder) that can be read.
%   It opens the file: in MATLAB R2026b on Linux, EXIST and DIR do not say that a .tar.xz is a file.
  file = fopen(path, 'r');
  yes = isscalar(file) && file >= 0;
  if yes
    [~, count] = fread(file, 1);
    fclose(file);
    yes = count == 1 || exist(path, 'dir') ~= 7;      % a folder opens on some systems, without bytes
  end
end
