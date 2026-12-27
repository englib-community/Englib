function yes = isoctave()
%ISOCTAVE  Whether this is GNU Octave and not MATLAB (internal).
  persistent known
  if isempty(known), known = exist('OCTAVE_VERSION', 'builtin') ~= 0; end
  yes = known;
end
