function path = loader()
%LOADER  The dynamic loader of this Linux system, or '' (internal).
%   Some systems (MATLAB Online has been seen to) kill a program that is started directly but let it
%   run when the loader starts it: `/lib64/ld-linux-x86-64.so.2 program arguments`.
  path = '';
  if ispc || ismac, return, end
  candidates = {'/lib64/ld-linux-x86-64.so.2', '/lib/ld-linux-aarch64.so.1', ...
                '/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2', ...
                '/lib/aarch64-linux-gnu/ld-linux-aarch64.so.1'};
  for k = 1:numel(candidates)
    if englib.internal.filethere(candidates{k}), path = candidates{k}; return, end
  end
end
