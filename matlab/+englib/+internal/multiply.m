function c = multiply(a, b)
%MULTIPLY  Product of two natural numbers of any size (internal).
%   A natural number is a row of digits in base 10^5, lowest first, without zeros at the end. A
%   sum of products of two digits is exact in a double for numbers of up to 4 million digits.
  base = 1e5;
  if isempty(a) || isempty(b), c = []; return, end
  c = conv(a, b);
  while any(c >= base)
    over = floor(c / base);
    c = [c - over * base, 0] + [0, over];
  end
  last = find(c, 1, 'last');
  c = c(1:last);
end
