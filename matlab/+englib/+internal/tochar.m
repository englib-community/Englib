function x = tochar(x)
%TOCHAR  A string scalar, "text", as a char vector, 'text'; anything else as it is (internal).
  if isa(x, 'string') && isscalar(x), x = char(x); end
end
