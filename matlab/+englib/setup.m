function program = setup(varargin)
%SETUP  Download the Englib checker of this release, once for each user and release.
%   The checker is a small program, compiled for each platform. Packages for MATLAB and Octave may
%   not hold programs, so this function fetches it when you ask for it, and nothing else in Englib
%   ever does. It
%     1. says what it downloads, from where and to where: the archive of your platform (Linux,
%        macOS on Apple silicon, or Windows) from the release of the same version on GitHub (a
%        .zip file in MATLAB, which opens it by itself; a .tar.xz file in Octave);
%     2. checks its SHA-256 against the one written in this package, and refuses any other file;
%     3. unpacks it into a folder of your user (see below), and checks an example with it.
%   Afterwards englib.require and the other functions find it. To remove it, delete the folder.
%
%   englib.setup('archive', file) does the same with an archive that you have downloaded yourself,
%   for a computer without access to the internet.
%   englib.setup('force', true) installs it again if it is there already.
%   program = englib.setup(...) gives the path of the program.
%
%   The folder is englib/VERSION in ~/.local/share on Linux, in ~/Library/Application Support on
%   macOS, and in %LOCALAPPDATA% on Windows.
%
%   You do not need this function if you have a checker already, from "pip install englib-check" or
%   built from the source: put it on the system PATH, or give its path in startup.m or .octaverc:
%     setenv('ENGLIB_CHECK', '/path/to/englib-check')
%   This variable always comes first.
%
%   The error englib:SetupFailed says what went wrong. Then nothing is installed.
%
%   See also englib.require, englib.loadProof.
  option = englib.internal.options({'archive', 'force'}, varargin, 'englib.setup');
  [version, checksums] = englib.internal.release();
  if isempty(checksums)
    failed(['this copy of Englib is not a released package, so it has no checker to download. ' ...
            'Use "pip install englib-check" or build it with "lake build englib-check", and ' ...
            'set the environment variable ENGLIB_CHECK to its path']);
  end
  folder = englib.internal.setupfolder();
  if ispc, name = 'englib-check.exe'; else, name = 'englib-check'; end
  program = fullfile(folder, name);
  if englib.internal.filethere(program) && ~(isfield(option, 'force') && option.force)
    fprintf('Englib: the checker is installed already: %s\n', program);
    if nargout == 0, clear program, end
    return
  end

  platform = platformname();
  row = find(strcmp(platform, checksums(:, 1)));
  if isempty(row)
    failed(['release ' version ' has no checker for ' platform ', only for ' ...
            strjoin(checksums(:, 1)', ', ')]);
  end
  top = ['englib-check-' version '-' platform];       % the archive has one folder of this name
  zipSum = checksums{row, 3};
  useZip = ~englib.internal.isoctave() && ~isempty(zipSum);
  work = tempname();
  mkdir(work);
  clean = onCleanup(@() cleanup(work, top, name));

  if isfield(option, 'archive')
    archive = englib.internal.tochar(option.archive);
    if ~ischar(archive), failed('the archive must be the name of a file'); end
    if ~englib.internal.filethere(archive), failed(['there is no archive ' archive]); end
    useZip = numel(archive) >= 4 && strcmpi(archive(end-3:end), '.zip');
    if useZip && isempty(zipSum)
      failed(['release ' version ' has no .zip archive: give the .tar.xz archive']);
    end
  else
    ext = '.tar.xz';
    if useZip, ext = '.zip'; end
    url = ['https://github.com/englib-community/Englib/releases/download/v' version '/' top ext];
    fprintf('Englib: downloading the checker\n  from %s\n  to   %s\n', url, folder);
    archive = fullfile(work, ['checker' ext]);
    download(url, archive);
  end
  if useZip, expected = zipSum; else, expected = checksums{row, 2}; end
  if ~strcmp(englib.internal.sha256(englib.internal.readbytes(archive)), expected)
    failed(sprintf('the file is not the archive of release %s: its SHA-256 is not\n  %s', ...
                   version, expected));
  end
  fprintf('  SHA-256 %s: as expected\n', expected);

  quoted = @englib.internal.quoted;
  found = fullfile(work, top, name);
  if useZip
    % MATLAB opens a .zip file by itself, on every system (a computer may have no `xz`)
    try
      unzip(archive, work);
      out = '';
    catch err
      out = err.message;
    end
    if ~ispc && englib.internal.filethere(found), system(['chmod +x ' quoted(found)]); end
  else
    if ispc, tar = '%SystemRoot%\System32\tar.exe'; else, tar = 'tar'; end
    [status, out] = system([tar ' -xf ' quoted(archive) ' -C ' quoted(work)]);
  end
  if ~englib.internal.filethere(found)
    failed(sprintf(['the archive could not be unpacked (a .tar.xz needs "tar" and "xz"). Unpack ' ...
                    'it with another program, and set the environment variable ENGLIB_CHECK to ' ...
                    'the path of %s. It said: %s'], name, strtrim(out)));
  end
  if exist(folder, 'dir') ~= 7
    [ok, why] = mkdir(folder);
    if ~ok, failed(['the folder ' folder ' cannot be made: ' why]); end
  end
  [ok, why] = movefile(found, program, 'f');
  if ~ok, failed(['the program cannot be written: ' why]); end
  % `movefile` may drop the permission to run (MATLAB Online does): give it again, after the move.
  if ~ispc, system(['chmod +x ' quoted(program)]); end

  before = getenv('ENGLIB_CHECK');
  setenv('ENGLIB_CHECK', program);
  back = onCleanup(@() setenv('ENGLIB_CHECK', before));
  try
    englib.require(struct('kind', 'noise-dose', 'country', 'US', 'law', '29-cfr-1910-95', ...
                          'periods', {{struct('level', 90, 'hours', 4)}}));
  catch err
    delete(program);
    failed(['the program does not run on this computer: ' err.message]);
  end
  fprintf('Englib: the checker of release %s is ready.\n', version);
  if ~isempty(before) && ~strcmp(before, program)
    fprintf('Note: the environment variable ENGLIB_CHECK names another one, which is used: %s\n', ...
            before);
  end
  if nargout == 0, clear program, end
end

function name = platformname()                  % as in .github/workflows/checker.yml
  if ispc
    name = 'windows-x86_64';
  elseif ismac
    % MATLAB for Intel processors may run on Apple silicon: ask the processor.
    [status, out] = system('sysctl -n hw.optional.arm64');
    if status == 0 && strcmp(strtrim(out), '1'), name = 'macos-arm64';
    else, name = 'macos-x86_64';
    end
  else
    [~, out] = system('uname -m');
    name = ['linux-' strtrim(out)];
  end
end

function download(url, file)
  try
    if exist('websave') ~= 0
      websave(file, url, weboptions('Timeout', 60));
    else
      [~, ok, why] = urlwrite(url, file);
      if ~ok, error('englib:SetupFailed', '%s', why); end
    end
  catch err
    failed(sprintf(['the download failed: %s\nYou can download the file with a browser and run ' ...
                    'englib.setup(''archive'', file)'], err.message));
  end
end

function cleanup(work, top, name)
  known = {fullfile(work, 'checker.tar.xz'), fullfile(work, 'checker.zip'), ...
           fullfile(work, top, name)};
  for k = 1:3
    if englib.internal.filethere(known{k}), delete(known{k}); end
  end
  inner = fullfile(work, top);
  if exist(inner, 'dir') == 7
    rest = dir(inner);
    for k = find(~[rest.isdir]), delete(fullfile(inner, rest(k).name)); end
    rmdir(inner);
  end
  if exist(work, 'dir') == 7, rmdir(work); end
end

function failed(why)
  error('englib:SetupFailed', 'englib.setup: %s', why);
end
