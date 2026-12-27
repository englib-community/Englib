function r = answers(cert)
%ANSWERS  The checker's answers for what englib.check and englib.require take (internal): a struct
%   or a containers.Map (a certificate), a file (a certificate or a stored proof), a folder of
%   stored proofs, or a cell array of these.
  cert = englib.internal.tochar(cert);
  if isa(cert, 'string'), cert = cellstr(cert); end
  if ~iscell(cert), cert = {cert}; end
  if isempty(cert), wrong('there is no certificate'); end
  files = {};
  given = {};
  folder = tempname();
  clean = onCleanup(@() remove(folder));
  for k = 1:numel(cert)
    c = englib.internal.tochar(cert{k});
    if ischar(c) && exist(c, 'dir') == 7
      found = proofsof(c);
      for i = 1:numel(found)
        [~, these] = englib.internal.readproof(found{i});
        files = [files, these];
        given = [given, these];
      end
    elseif ischar(c)
      if ~englib.internal.filethere(c), wrong(['there is no file or folder ' c]); end
      these = {c};
      if ~isempty(strfind(char(englib.internal.readbytes(c)), '"englibProof"'))
        [~, these] = englib.internal.readproof(c);
      end
      files = [files, these];
      given = [given, these];
    elseif (isstruct(c) && isscalar(c)) || isa(c, 'containers.Map')
      text = englib.internal.toutf8(englib.internal.encode(c));
      if exist(folder, 'dir') ~= 7, mkdir(folder); end
      file = fullfile(folder, sprintf('certificate%d.json', k));
      f = fopen(file, 'w');
      if f < 0, wrong(['the temporary folder cannot be written: ' folder]); end
      fwrite(f, text);
      fclose(f);
      files{end+1} = file;
      given{end+1} = '';
    else
      wrong(['a certificate is a struct or the name of a file, not a ' class(c) ' of size ' ...
             strrep(strtrim(sprintf('%d ', size(c))), ' ', 'x')]);
    end
  end
  r = englib.internal.runchecker(files);
  [r.file] = given{:};
end

function found = proofsof(folder)               % the stored proofs of a folder
  names = dir(fullfile(folder, '*.json'));
  names = sort({names.name});
  names = names(cellfun('isempty', regexp(names, '\.cert\.json$', 'once')));
  if isempty(names), wrong(['there is no stored proof in the folder ' folder]); end
  found = cellfun(@(n) fullfile(folder, n), names, 'UniformOutput', false);
end

function wrong(why)
  error('englib:InvalidInput', '%s', why);
end

function remove(folder)
  if exist(folder, 'dir') == 7
    delete(fullfile(folder, '*.json'));
    rmdir(folder);
  end
end
