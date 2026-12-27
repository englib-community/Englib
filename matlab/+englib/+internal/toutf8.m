function b = toutf8(t)
%TOUTF8  The UTF-8 bytes of a text (internal). Octave's texts are UTF-8 already.
  if englib.internal.isoctave() || all(t < 128)
    b = uint8(t);
  else
    b = unicode2native(t, 'UTF-8');
  end
end
