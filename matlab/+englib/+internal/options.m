function out = options(allowed, pairs, name)
%OPTIONS  Name-value arguments as a struct (internal).
%   Names in ALLOWED (a cell array) are found without regard to case and to the character _, so
%   'startError' and 'start_error' are the same. NAME is the function, for the message.
  out = struct();
  same = @(a) lower(strrep(a, '_', ''));
  if mod(numel(pairs), 2) ~= 0
    error('englib:InvalidInput', '%s: options come in pairs, ''name'', value. They are: %s', ...
          name, strjoin(allowed, ', '));
  end
  for k = 1:2:numel(pairs)
    given = englib.internal.tochar(pairs{k});
    if ~ischar(given), given = '?'; end
    which = find(strcmp(same(given), cellfun(same, allowed, 'UniformOutput', false)));
    if isempty(which)
      error('englib:InvalidInput', '%s has no option ''%s''. The options are: %s', name, given, ...
            strjoin(allowed, ', '));
    end
    out.(allowed{which}) = pairs{k + 1};
  end
end
