function ok = inrange(x, low, high)
%INRANGE  Which elements of X are in the exact range whose ends for doubles are LOW and HIGH
%   (internal). See "The guard" in docs/stored-proofs.md: for a double this is the comparison with
%   the exact ends, and a single becomes a double without rounding. NaN is in no range.
  x = full(x);
  d = double(real(x));
  ok = low <= d & d <= high & imag(x) == 0;
  if isa(x, 'int64') || isa(x, 'uint64')
    % Above 2^53 an integer may lie between two doubles: then d must not be an end itself.
    ok = ok & (abs(d) < 2^53 | (low < d & d < high));
  end
end
