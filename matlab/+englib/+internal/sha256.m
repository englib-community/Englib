function hex = sha256(bytes, how)
%SHA256  The SHA-256 of bytes (uint8, or char with codes up to 255), as 64 hexadecimal digits.
%   Internal. No toolbox is needed: it uses Octave's hash, or Java's MessageDigest in MATLAB, or, in
%   a MATLAB without Java, the calculation of FIPS 180-4 written out here (slow for large files).
%   HOW, for the tests, is 'octave', 'java' or 'plain'.
  bytes = uint8(bytes(:)');
  if nargin < 2
    if englib.internal.isoctave(), how = 'octave';
    elseif usejava('jvm'), how = 'java';
    else, how = 'plain';
    end
  end
  switch how
    case 'octave'
      hex = hash('sha256', char(bytes));
    case 'java'
      digest = javaMethod('getInstance', 'java.security.MessageDigest', 'SHA-256');
      if ~isempty(bytes), digest.update(typecast(bytes, 'int8')); end
      out = typecast(int8(digest.digest()), 'uint8');
      hex = sprintf('%02x', out);
    otherwise
      hex = plain(bytes);
  end
end

function hex = plain(bytes)                     % FIPS 180-4, sections 4 to 6
  % The first 32 bits of the fractions of the cube roots of the first 64 primes, and of the
  % square roots of the first 8 (sections 4.2.2 and 5.3.3).
  k = uint32(hex2dec(reshape([ ...
    '428a2f9871374491b5c0fbcfe9b5dba53956c25b59f111f1923f82a4ab1c5ed5' ...
    'd807aa9812835b01243185be550c7dc372be5d7480deb1fe9bdc06a7c19bf174' ...
    'e49b69c1efbe47860fc19dc6240ca1cc2de92c6f4a7484aa5cb0a9dc76f988da' ...
    '983e5152a831c66db00327c8bf597fc7c6e00bf3d5a7914706ca635114292967' ...
    '27b70a852e1b21384d2c6dfc53380d13650a7354766a0abb81c2c92e92722c85' ...
    'a2bfe8a1a81a664bc24b8b70c76c51a3d192e819d6990624f40e3585106aa070' ...
    '19a4c1161e376c082748774c34b0bcb5391c0cb34ed8aa4a5b9cca4f682e6ff3' ...
    '748f82ee78a5636f84c878148cc7020890befffaa4506cebbef9a3f7c67178f2'], 8, [])'));
  h = uint32(hex2dec(reshape( ...
    '6a09e667bb67ae853c6ef372a54ff53a510e527f9b05688c1f83d9ab5be0cd19', 8, [])'));
  n = numel(bytes);
  bits = floor(mod(n * 8 ./ 256 .^ (7:-1:0), 256));
  m = double([bytes, 128, zeros(1, mod(-n - 9, 64)), bits]);
  words = uint32([2^24 2^16 2^8 1] * reshape(m, 4, []));
  turn = @(x, r) bitor(bitshift(x, -r), bitshift(x, 32 - r));
  add = @(varargin) uint32(mod(sum(cellfun(@double, varargin)), 2^32));
  w = zeros(1, 64, 'uint32');
  for block = 0:16:numel(words)-16
    w(1:16) = words(block + (1:16));
    for t = 17:64
      x = w(t-15);  y = w(t-2);
      w(t) = add(w(t-16), bitxor(bitxor(turn(x, 7), turn(x, 18)), bitshift(x, -3)), ...
                 w(t-7), bitxor(bitxor(turn(y, 17), turn(y, 19)), bitshift(y, -10)));
    end
    v = h;
    for t = 1:64
      a = v(1);  e = v(5);
      choose = bitxor(bitand(e, v(6)), bitand(bitcmp(e), v(7)));
      most = bitxor(bitxor(bitand(a, v(2)), bitand(a, v(3))), bitand(v(2), v(3)));
      t1 = add(v(8), bitxor(bitxor(turn(e, 6), turn(e, 11)), turn(e, 25)), choose, k(t), w(t));
      t2 = add(bitxor(bitxor(turn(a, 2), turn(a, 13)), turn(a, 22)), most);
      v = [add(t1, t2); v(1:3); add(v(4), t1); v(5:7)];
    end
    h = uint32(mod(double(h) + double(v), 2^32));
  end
  hex = sprintf('%08x', h);
end
