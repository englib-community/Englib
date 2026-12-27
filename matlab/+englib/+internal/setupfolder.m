function d = setupfolder()
%SETUPFOLDER  Where englib.setup puts the checker of this release, for this user (internal).
  if ispc
    top = getenv('LOCALAPPDATA');
    if isempty(top), top = getenv('USERPROFILE'); end
  elseif ismac
    top = fullfile(getenv('HOME'), 'Library', 'Application Support');
  else
    top = getenv('XDG_DATA_HOME');
    if isempty(top), top = fullfile(getenv('HOME'), '.local', 'share'); end
  end
  d = fullfile(top, 'englib', englib.internal.release());
end
