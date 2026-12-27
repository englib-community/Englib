function r = call(check, args, strict)
%CALL  Send one check to Englib and read the answer (internal).
%   Runs "python3 -m englib" from this Englib copy (set ENGLIB_PYTHON to use another Python;
%   it needs numpy and scipy). Raises the error englib:NotProven when STRICT is true and the
%   claim is not proved.
  here = fileparts(mfilename('fullpath'));
  root = fileparts(fileparts(here));
  py = getenv('ENGLIB_PYTHON');
  if isempty(py)
    if ispc, py = 'python'; else, py = 'python3'; end
  end
  old = getenv('PYTHONPATH');
  pypath = fullfile(root, 'python');
  if ~isempty(old), pypath = [pypath pathsep old]; end
  oldHome = getenv('ENGLIB_HOME');
  setenv('PYTHONPATH', pypath);
  if isempty(oldHome), setenv('ENGLIB_HOME', root); end
  req = [tempname() '.json'];
  fid = fopen(req, 'w');
  fprintf(fid, '%s', englib.encode(struct('check', check, 'args', args)));
  fclose(fid);
  [~, out] = system(sprintf('"%s" -m englib "%s"', py, req));
  delete(req);
  setenv('PYTHONPATH', old);
  if isempty(oldHome), setenv('ENGLIB_HOME', ''); end
  lines = strsplit(strtrim(out), sprintf('\n'));
  try
    r = jsondecode(lines{end});
  catch
    error('englib:bridge', 'no answer from "%s -m englib":\n%s', py, out);
  end
  if isempty(r.error), r.error = ''; end
  if strict && ~r.ok
    error('englib:NotProven', 'NOT PROVED %s: %s', r.what, r.error);
  end
end
