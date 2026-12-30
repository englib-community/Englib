function r = runchecker(files)
%RUNCHECKER  The checker's answer for each certificate file, as a struct array (internal).
%   Raises englib:CheckerMissing unless there is one clear answer for each file.
  if ispc, most = 20; else, most = 200; end     % a command line has a greatest length
  if numel(files) > most
    r = [englib.internal.runchecker(files(1:most)), englib.internal.runchecker(files(most+1:end))];
    return
  end
  program = englib.internal.checker();
  out = tempname();
  clean = onCleanup(@() remove(out));
  names = cellfun(@(f) [' ' englib.internal.quoted(f)], files, 'UniformOutput', false);
  if ispc, null = 'NUL'; else, null = '/dev/null'; end
  % The answer goes through a file: it is UTF-8, which a Windows console may not be.
  command = [' --json' [names{:}] ' > ' englib.internal.quoted(out) ' 2> ' null];
  % Once the loader was needed, it is used at once: a refused start prints a message of the shell
  persistent viaLoader
  if isempty(viaLoader), viaLoader = ''; end
  if ~isempty(viaLoader) && strcmp(viaLoader{1}, program)
    status = system([englib.internal.quoted(viaLoader{2}) ' ' ...
                     englib.internal.quoted(program) command]);
  else
    status = system([englib.internal.quoted(program) command]);
    if ~any(status == [0 1]) && ~isempty(englib.internal.loader())
      % started directly, the program may be refused (status 126 or 137 in MATLAB Online): the
      % loader of the system can start it
      status = system([englib.internal.quoted(englib.internal.loader()) ' ' ...
                       englib.internal.quoted(program) command]);
      if any(status == [0 1]), viaLoader = {program, englib.internal.loader()}; end
    end
  end
  lines = {};
  if any(status == [0 1]) && englib.internal.filethere(out)
    lines = strsplit(char(englib.internal.readbytes(out)), char(10));
    lines = lines(~cellfun('isempty', strtrim(lines)));
  end
  if numel(lines) ~= numel(files)
    error('englib:CheckerMissing', ['the Englib checker gave no answer (exit status %d), so ' ...
          'nothing was decided. The program is "%s". To install it, run englib.setup once, or ' ...
          'set the environment variable ENGLIB_CHECK to its path. Status 126 or 127: the ' ...
          'program is not allowed to run or not found'], status, program);
  end
  r = struct('ok', {}, 'kind', {}, 'verdict', {}, 'summary', {}, 'error', {}, 'evidence', {}, ...
             'file', {});
  for k = 1:numel(lines)
    try
      a = englib.internal.parsejson(lines{k});
      ok = field(a, 'ok', []);
      if ~(islogical(ok) && isscalar(ok)), error('englib:Damaged', 'no field ok'); end
    catch err
      error('englib:CheckerMissing', 'the answer of "%s" is not understood (%s): %s', program, ...
            err.message, lines{k});
    end
    evidence = field(a, 'evidenceNeeded', {});
    evidence = cellfun(@englib.internal.fromutf8, evidence, 'UniformOutput', false);
    % The summary ends with the same evidence.
    summary = regexprep(field(a, 'summary', ''), ';? *evidence still needed.*$', '');
    r(k) = struct('ok', ok, 'kind', field(a, 'kind', ''), 'verdict', field(a, 'verdict', ''), ...
                  'summary', summary, 'error', field(a, 'error', ''), 'evidence', {evidence}, ...
                  'file', files{k});
    for f = {'verdict', 'summary', 'error'}
      r(k).(f{1}) = englib.internal.fromutf8(r(k).(f{1}));
    end
  end
end

function v = field(o, key, default)
  k = find(strcmp(key, o.keys));
  if isempty(k) || isempty(o.values{k}), v = default; else, v = o.values{k}; end
end

function remove(file)
  if englib.internal.filethere(file), delete(file); end
end
