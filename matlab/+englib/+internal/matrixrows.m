function c = matrixrows(A, name, rows, columns)
%MATRIXROWS  A matrix as a list of rows for a request (internal).
%   Raises englib:InvalidInput, about the argument NAME, unless A is a real matrix of the given
%   size. An empty ROWS or COLUMNS allows any.
  if ~isnumeric(A) || ~isreal(A) || ndims(A) > 2
    error('englib:InvalidInput', '%s is a matrix of real numbers', name);
  end
  if ~isempty(rows) && size(A, 1) ~= rows
    error('englib:InvalidInput', '%s has %d rows, and %d are needed', name, size(A, 1), rows);
  end
  if ~isempty(columns) && size(A, 2) ~= columns
    error('englib:InvalidInput', '%s has %d columns, and %d are needed', name, size(A, 2), columns);
  end
  A = full(double(A));
  c = arrayfun(@(i) num2cell(A(i, :)), 1:size(A, 1), 'UniformOutput', false);
end
