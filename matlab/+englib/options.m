function [args, strict] = options(args, pairs)
%OPTIONS  Name-value pairs into the request (internal). 'strict', false returns the answer
%   instead of raising englib:NotProven.
  strict = true;
  if mod(numel(pairs), 2) ~= 0
    error('englib:options', 'options come in pairs: ''name'', value');
  end
  for k = 1:2:numel(pairs)
    name = pairs{k};
    if strcmpi(name, 'strict')
      strict = logical(pairs{k + 1});
    else
      args.(name) = pairs{k + 1};
    end
  end
end
