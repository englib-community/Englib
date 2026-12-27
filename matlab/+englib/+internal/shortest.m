function c = shortest(x)
%SHORTEST  Each finite number as the shortest usual decimal that reads back as the same double, in a
%   cell array (internal). 0.1 is '0.1', and the checker reads exactly 1/10.
  if isinteger(x)
    c = arrayfun(@(v) sprintf('%d', v), x(:)', 'UniformOutput', false);
    return
  end
  x = double(x(:)');
  if any(~isfinite(x))
    error('englib:InvalidInput', 'a number is NaN or infinite: it has no exact value');
  end
  x(x == 0) = 0;                                % -0 is 0
  c = cell(size(x));
  rest = 1:numel(x);
  width = 26;                                   % above -1.2345678901234567e-300
  for digits = 15:17                            % 17 digits are always enough
    if isempty(rest), break, end
    line = sprintf(sprintf('%%-%d.%dg', width, digits), x(rest));
    texts = cellstr(reshape(line, width, [])')';
    same = sscanf(line, '%f')' == x(rest);
    if digits == 17, same(:) = true; end
    c(rest(same)) = texts(same);
    rest = rest(~same);
  end
end
