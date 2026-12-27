function r = fraction(x)
%FRACTION  An exact fraction of any size (internal).
%   X is a text 'n' or 'n/d', a finite double (the number that it holds), or a number that
%   englib.internal.parsejson read (the decimal that is written). R has the fields negative, num
%   and den (natural numbers, see englib.internal.multiply) and near, a double close to it.
  if ischar(x)
    negative = strncmp(x, '-', 1);
    parts = regexp(x(1 + negative : end), '/', 'split');
    if numel(parts) > 2 || ~all(cellfun(@(p) ~isempty(p) && all(p >= '0' & p <= '9'), parts))
      damaged('"%s" is not a fraction', x);
    end
    r = struct('negative', negative, 'num', natural(parts{1}), 'den', 1, ...
               'near', str2double(parts{1}));
    if numel(parts) == 2
      r.den = natural(parts{2});
      if isempty(r.den), damaged('"%s" has the denominator 0', x); end
      r.near = r.near / str2double(parts{2});
    end
  elseif isstruct(x) && isfield(x, 'number')
    t = x.number;
    negative = t(1) == '-';
    e = [find(t == 'e' | t == 'E'), numel(t) + 1];
    digits = t(1 + negative : e(1) - 1);
    point = [find(digits == '.'), numel(digits)];
    ten = point(1) - numel(digits);
    maxDigits = 5;                              % of an exponent: far above any number format
    if numel(t) - e(1) > maxDigits + 1, damaged('the number %s is too large or small', t); end
    if e(1) < numel(t), ten = ten + str2double(t(e(1)+1 : end)); end
    r = struct('negative', negative, 'num', natural(digits(digits ~= '.')), 'den', 1, ...
               'near', abs(str2double(t)));
    if ten > 0, r.num = englib.internal.multiply(r.num, tenTo(ten)); end
    if ten < 0, r.den = tenTo(-ten); end
  elseif isa(x, 'double') && isscalar(x) && abs(x) < Inf
    [f, e] = log2(abs(x));                      % abs(x) = f * 2^e, and f * 2^53 is an integer
    r = struct('negative', x < 0, 'num', natural(sprintf('%.0f', f * 2^53)), 'den', 1, ...
               'near', abs(x));
    if e > 53, r.num = englib.internal.multiply(r.num, twoTo(e - 53)); end
    if e < 53, r.den = twoTo(53 - e); end
  else
    damaged('%s', 'a number is missing');
  end
  if r.negative, r.near = -r.near; end
end

function a = natural(digits)
  digits = [repmat('0', 1, mod(-numel(digits), 5)), digits];
  a = fliplr([1e4 1e3 1e2 1e1 1] * (reshape(digits, 5, []) - '0'));
  a = a(1:max([0, find(a, 1, 'last')]));
end

function a = tenTo(k)
  a = [zeros(1, floor(k / 5)), 10 ^ mod(k, 5)];
end

function a = twoTo(k)
  persistent known
  if numel(known) < k || isempty(known{k})
    a = 1;
    for step = [repmat(16, 1, floor(k / 16)), mod(k, 16)]
      a = englib.internal.multiply(a, natural(sprintf('%d', 2 ^ step)));
    end
    known{k} = a;
  end
  a = known{k};
end

function damaged(varargin)
  error('englib:Damaged', varargin{:});
end
