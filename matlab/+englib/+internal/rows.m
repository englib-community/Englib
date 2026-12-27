function c = rows(A)
%ROWS  A matrix as a list of rows, for an Englib request (internal).
  A = full(double(A));
  c = cell(1, size(A, 1));
  for i = 1:size(A, 1)
    c{i} = num2cell(A(i, :));
  end
end
