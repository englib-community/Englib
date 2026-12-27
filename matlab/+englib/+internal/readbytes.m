function b = readbytes(file)
%READBYTES  The bytes of a file as a row of uint8; an error if it cannot be read (internal).
  [f, why] = fopen(file, 'r');
  if f < 0, error('englib:Damaged', 'it cannot be read (%s)', why); end
  b = fread(f, Inf, '*uint8')';
  fclose(f);
end
