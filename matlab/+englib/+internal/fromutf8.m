function t = fromutf8(bytes)
%FROMUTF8  UTF-8 bytes as a text of this program (internal). Octave's texts are UTF-8 already.
  t = char(bytes(:)');
  if ~englib.internal.isoctave() && any(bytes > 127)
    t = native2unicode(uint8(t), 'UTF-8');
  end
end
