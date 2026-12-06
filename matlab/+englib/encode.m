function s = encode(x)
%ENCODE  JSON text for an Englib request (internal).
%   Numbers are written as the shortest decimal that reads back as the same double, as
%   text, so that Englib reads them exactly. A cell array is a JSON list, a struct an object,
%   a char array a string, a logical scalar true or false. A numeric scalar is one number;
%   any other numeric array is a list (use englib.rows for a matrix).
  if ischar(x)
    s = ['"' strrep(strrep(x, '\', '\\'), '"', '\"') '"'];
  elseif islogical(x) && isscalar(x)
    if x, s = 'true'; else, s = 'false'; end
  elseif isnumeric(x) && isscalar(x)
    s = ['"' dec(double(x)) '"'];
  elseif isnumeric(x) || islogical(x)
    x = double(x(:)');
    parts = arrayfun(@(v) ['"' dec(v) '"'], x, 'UniformOutput', false);
    s = ['[' strjoin(parts, ',') ']'];
  elseif iscell(x)
    parts = cellfun(@englib.encode, x(:)', 'UniformOutput', false);
    s = ['[' strjoin(parts, ',') ']'];
  elseif isstruct(x)
    f = fieldnames(x);
    parts = cell(1, numel(f));
    for k = 1:numel(f)
      parts{k} = ['"' f{k} '":' englib.encode(x.(f{k}))];
    end
    s = ['{' strjoin(parts, ',') '}'];
  else
    error('englib:encode', 'cannot send a value of class %s', class(x));
  end
end

function s = dec(v)
  if ~isfinite(v)
    error('englib:encode', 'a number is NaN or infinite');
  end
  if v == fix(v) && abs(v) < 1e15
    s = sprintf('%d', v);
    return
  end
  for p = 1:17
    s = sprintf(sprintf('%%.%dg', p), v);
    if str2double(s) == v
      return
    end
  end
end
