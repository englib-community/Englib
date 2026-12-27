function s = encode(x)
%ENCODE  JSON text of a value, for a certificate or a request (internal).
%   Unlike jsonencode it keeps each number: it writes the shortest decimal that reads back as the
%   same double. A struct is an object, a struct array or a table a list of objects, a cell array a
%   list, a vector a list of numbers, a matrix a list of rows, a text a text ('1/3' is an exact
%   fraction for the checker), and [] an empty list. A list of one item is written {x}.
  if isa(x, 'string')
    if isscalar(x), x = char(x); else, x = cellstr(x); end
  elseif isa(x, 'table')
    x = table2struct(x);
    if isscalar(x), x = {x}; end
  end
  if ischar(x)
    if size(x, 1) > 1, fail('a text has several rows: use a cell array of texts'); end
    s = ['"' escaped(x) '"'];
  elseif isstruct(x) && isscalar(x)
    f = fieldnames(x);
    parts = cell(1, numel(f));
    for k = 1:numel(f)
      parts{k} = ['"' escaped(f{k}) '":' englib.internal.encode(x.(f{k}))];
    end
    s = ['{' strjoin(parts, ',') '}'];
  elseif isa(x, 'containers.Map')
    f = keys(x);
    if ~iscellstr(f), fail('the keys of a containers.Map must be texts here'); end
    parts = cellfun(@(k) ['"' escaped(k) '":' englib.internal.encode(x(k))], f, ...
                    'UniformOutput', false);
    s = ['{' strjoin(parts, ',') '}'];
  elseif iscell(x) || isstruct(x)
    if iscell(x), get = @(k) englib.internal.encode(x{k});
    else, get = @(k) englib.internal.encode(x(k));
    end
    s = ['[' strjoin(arrayfun(get, 1:numel(x), 'UniformOutput', false), ',') ']'];
  elseif isempty(x) && (isnumeric(x) || islogical(x))
    s = '[]';
  elseif isnumeric(x) || islogical(x)
    if ~isreal(x), fail('a number is complex'); end
    x = full(x);
    if ndims(x) > 2, fail('an array has more than two dimensions: use cell arrays'); end
    if ~isvector(x)                             % row by row
      rows = arrayfun(@(k) englib.internal.encode(x(k, :)), 1:size(x, 1), ...
                      'UniformOutput', false);
      s = ['[' strjoin(rows, ',') ']'];
      return
    end
    if islogical(x)
      names = {'false', 'true'};
      s = strjoin(names(x(:)' + 1), ',');
    else
      s = strjoin(englib.internal.shortest(x), ',');
    end
    if ~isscalar(x), s = ['[' s ']']; end
  else
    fail(['a value of class ' class(x) ' cannot be written in a certificate']);
  end
end

function s = escaped(s)
  s = strrep(strrep(s, '\', '\\'), '"', '\"');
  for code = find(ismember(0:31, double(s))) - 1
    s = strrep(s, char(code), sprintf('\\u%04x', code));
  end
end

function fail(why)
  error('englib:InvalidInput', '%s', why);
end
