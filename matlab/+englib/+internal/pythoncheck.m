function r = pythoncheck(name, args, option, print)
%PYTHONCHECK  Send one check to Englib's Python and read the answer (internal).
%   R = pythoncheck(NAME, ARGS, OPTION, PRINT) runs "python3 -m englib" on the check NAME with the
%   arguments ARGS and those in OPTION, whose field strict says whether a failure is an error. It
%   raises englib:NotProven, englib:Disproved, englib:CheckerMissing or englib:InvalidInput.
%
%   Python is the program in the environment variable ENGLIB_PYTHON, else the one that pyenv gives
%   in MATLAB, else python3 (python on Windows). It needs numpy and scipy, and the package
%   englib-cert unless this file is in the repository of Englib, which has it.
  strict = true;
  if isfield(option, 'strict')
    strict = logical(option.strict);
    option = rmfield(option, 'strict');
  end
  for f = fieldnames(option)', args.(f{1}) = option.(f{1}); end

  root = englib.internal.repository();
  variables = {};
  if ~isempty(root)
    path = fullfile(root, 'python');
    if ~isempty(getenv('PYTHONPATH')), path = [path pathsep getenv('PYTHONPATH')]; end
    variables = {'PYTHONPATH', path};
    if isempty(getenv('ENGLIB_HOME')), variables = [variables, {'ENGLIB_HOME', root}]; end
  end
  if isempty(getenv('ENGLIB_CHECK')) && isempty(getenv('ENGLIB_HOME'))
    program = englib.internal.checker();        % the one that englib.setup installed
    if isempty(root) && englib.internal.filethere(program)
      variables = [variables, {'ENGLIB_CHECK', program}];
    end
  end
  if ~ispc && ~ismac && ~englib.internal.isoctave()
    variables = [variables, {'LD_LIBRARY_PATH', ''}];     % MATLAB's own libraries break numpy
  end
  before = cellfun(@getenv, variables(1:2:end), 'UniformOutput', false);
  restore = onCleanup(@() cellfun(@putback, variables(1:2:end), before));
  cellfun(@setenv, variables(1:2:end), variables(2:2:end));

  request = [tempname() '.json'];
  clean = onCleanup(@() delete(request));
  text = englib.internal.toutf8(englib.internal.encode(struct('check', name, 'args', args)));
  f = fopen(request, 'w');
  fwrite(f, text);
  fclose(f);
  program = python();
  [~, out] = system([englib.internal.quoted(program) ' -m englib ' ...
                     englib.internal.quoted(request) ' 2>&1']);
  lines = strsplit(out, char(10));
  lines = lines(strncmp(lines, '{', 1));        % beside the answer there may be warnings
  try
    r = jsondecode(lines{end});
    r.ok = logical(r.ok);
  catch
    error('englib:CheckerMissing', ['Python gave no answer, so nothing was decided. This check ' ...
          'runs "%s -m englib", which needs: pip install "englib-cert[numpy,check]". Set the ' ...
          'environment variable ENGLIB_PYTHON to use another Python. It said:\n%s'], program, out);
  end
  if ~isfield(r, 'failure'), r.failure = ''; end          % an older englib-cert
  for f = {'error', 'failure'}
    if isempty(r.(f{1})), r.(f{1}) = ''; end
  end
  if isempty(r.evidence), r.evidence = {}; end
  if strcmp(r.failure, 'CheckerMissing')
    error('englib:CheckerMissing', '%s', r.error);
  elseif strcmp(r.what, 'request')
    error('englib:InvalidInput', 'englib.%s: %s', name, r.error);
  end
  r = englib.internal.finish(r, strict, print);
end

function putback(name, value)
  if isempty(value) && exist('unsetenv') ~= 0, unsetenv(name); else, setenv(name, value); end
end

function program = python()
  program = getenv('ENGLIB_PYTHON');
  if isempty(program) && ~englib.internal.isoctave() && exist('pyenv', 'file') ~= 0
    try
      e = pyenv();
      program = char(e.Executable);
    catch
      program = '';
    end
  end
  if isempty(program)
    if ispc, program = 'python'; else, program = 'python3'; end
  end
end
