function c = numbers(x, name, n)
%NUMBERS  A vector as a list of numbers for a request, also when it has one element (internal).
%   Raises englib:InvalidInput, about the argument NAME, unless X is a real vector (of N elements,
%   if N is given).
  if ~isnumeric(x) || ~isreal(x) || (~isvector(x) && ~isempty(x))
    error('englib:InvalidInput', '%s is a vector of real numbers', name);
  end
  if nargin > 2 && numel(x) ~= n
    error('englib:InvalidInput', '%s has %d elements, and %d are needed', name, numel(x), n);
  end
  c = num2cell(full(double(x(:)')));
end
