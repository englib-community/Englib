function yes = inlowestterms(t)
%INLOWESTTERMS  Whether a text 'n' or 'n/d' is written in lowest terms (internal).
%   Then the same number is always the same text, without zeros in front, '-0' or '/1'.
  r = englib.internal.fraction(t);
  parts = regexp(t(1 + r.negative : end), '/', 'split');
  if isempty(r.num) || numel(parts) == 1
    yes = strcmp(t, '0') || (numel(parts) == 1 && parts{1}(1) ~= '0');
    return
  end
  yes = parts{1}(1) ~= '0' && parts{2}(1) ~= '0' && ~isequal(r.den, 1) && coprime(r.num, r.den);
end

function yes = coprime(a, b)                    % no common divisor above 1
  limit = 3;                                    % so many digits in base 10^5 fit in a double
  if numel(a) <= limit && numel(b) <= limit
    base = 1e5 .^ (0:limit-1);
    yes = gcd(sum(a .* base(1:numel(a))), sum(b .* base(1:numel(b)))) == 1;
    return
  end
  yes = false;
  if mod(a(1), 2) == 0 && mod(b(1), 2) == 0, return, end
  a = withoutTwos(a);
  b = withoutTwos(b);
  while true                                    % the binary algorithm; both are odd here
    if isequal(a, 1) || isequal(b, 1), yes = true; return, end
    n = max(numel(a), numel(b));
    d = [a, zeros(1, n - numel(a))] - [b, zeros(1, n - numel(b))];
    k = find(d, 1, 'last');
    if isempty(k), return, end                  % equal, and above 1
    if d(k) < 0, d = -d; b = a; end             % b becomes the smaller one, a the difference
    while any(d < 0), low = d < 0; d = d + 1e5 * low - [0, low(1:end-1)]; end
    a = withoutTwos(d(1:find(d, 1, 'last')));
  end
end

function a = withoutTwos(a)                     % divided by 2 until it is odd
  while mod(a(1), 2) == 0
    two = gcd(a(1), 32);                        % 32 divides 10^5, so each digit is on its own
    a = floor(a / two) + 1e5 / two * [mod(a(2:end), two), 0];
    if a(end) == 0, a(end) = []; end
  end
end
