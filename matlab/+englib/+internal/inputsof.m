function x = inputsof(proof, args)
%INPUTSOF  The values of each input of a proof, as a cell array (internal).
%   ARGS are the arguments of a call, in one of the ways that "help englib.Proof" lists.
  names = proof.inputs;
  n = numel(names);
  one = numel(args) == 1;
  if one && ((isstruct(args{1}) && isscalar(args{1})) || isa(args{1}, 'table'))
    s = args{1};
    if isstruct(s), has = fieldnames(s); else, has = s.Properties.VariableNames; end
    missing = setdiff(names, has);
    if ~isempty(missing)
      error('englib:InvalidInput', 'the input %s of the proof "%s" is missing', ...
            strjoin(missing, ', '), proof.name);
    end
    x = cellfun(@(k) s.(k), names, 'UniformOutput', false);
  elseif numel(args) == n
    x = args;
  elseif one && isvector(args{1}) && numel(args{1}) == n && ~iscell(args{1})
    x = num2cell(full(args{1}(:)'));
  else
    error('englib:InvalidInput', ['the proof "%s" has %d inputs: %s. Give one argument for ' ...
          'each, or one vector with a number for each'], proof.name, n, strjoin(names, ', '));
  end
  for k = 1:n
    if ~isnumeric(x{k})
      error('englib:InvalidInput', 'the input %s is a number or an array of numbers, not a %s', ...
            names{k}, class(x{k}));
    end
  end
end
