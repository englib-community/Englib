function [version, checksums] = release()
%RELEASE  The release that this copy belongs to, and the SHA-256 of its checker (internal).
%   packages/stage_matlab.py writes both when it makes the packages. In the repository they are
%   empty, and englib.setup says so. CHECKSUMS has a row {platform, SHA-256 of the .tar.xz archive,
%   SHA-256 of the .zip archive} for each platform, as published with the release; the last is empty
%   for a release that has no .zip archive.
  version = '0.0.0';
  checksums = cell(0, 3);
end
