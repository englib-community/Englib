function root = repository()
%REPOSITORY  The repository of Englib that holds this file, or '' for an installed package
%   (internal).
  root = fileparts(fileparts(fileparts(fileparts(mfilename('fullpath')))));
  if exist(fullfile(root, 'CheckCert.lean'), 'file') ~= 2, root = ''; end
end
