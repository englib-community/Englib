function program = checker()
%CHECKER  The checker to run (internal): the program in the environment variable ENGLIB_CHECK, else
%   that of the repository ENGLIB_HOME, else the one that englib.setup installed, else that of the
%   repository that holds this file, if it is built, else englib-check on the PATH.
  program = getenv('ENGLIB_CHECK');
  if ~isempty(program), return, end
  home = getenv('ENGLIB_HOME');
  if ~isempty(home)
    program = fullfile(home, 'scripts', 'englib-check');
    return
  end
  if ispc, name = 'englib-check.exe'; else, name = 'englib-check'; end
  program = fullfile(englib.internal.setupfolder(), name);
  if englib.internal.filethere(program), return, end
  root = englib.internal.repository();
  if ~isempty(root) && exist(fullfile(root, '.lake', 'build', 'lib', 'lean', 'Englib'), 'dir') == 7
    program = fullfile(root, 'scripts', 'englib-check');
    return
  end
  program = 'englib-check';
end
