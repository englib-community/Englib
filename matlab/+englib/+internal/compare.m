function c = compare(a, b)
%COMPARE  -1, 0 or 1: how two exact fractions compare (internal, see englib.internal.fraction).
  far = 1e-12;                                  % much more than the rounding of the field near
  size = max(abs(a.near), abs(b.near));
  if size < 1e300 && size > 1e-290 && abs(a.near - b.near) > far * size
    c = sign(a.near - b.near);
    return
  end
  x = side(a.num, b.den, a.negative);
  y = side(b.num, a.den, b.negative);
  n = max(numel(x), numel(y));
  x(end+1:n) = 0;
  y(end+1:n) = 0;
  k = find(x ~= y, 1, 'last');
  if isempty(k), c = 0; else, c = sign(x(k) - y(k)); end
end

function p = side(num, den, negative)           % digits with the sign of the number
  p = englib.internal.multiply(num, den);
  if negative, p = -p; end
end
