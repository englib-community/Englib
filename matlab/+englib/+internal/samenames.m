function samenames(proof, fun, names)
%SAMENAMES  Raise englib:InvalidInput if FUN cannot take the inputs of a proof (internal).
%   NAMES are the names of its inputs, or {} if they are not given.
  n = numel(proof.inputs);
  listed = strjoin(proof.inputs, ', ');
  if ~isempty(names)
    if ~isequal(cellstr(names(:))', proof.inputs)
      error('englib:InvalidInput', 'guard: the inputs of the proof "%s" are, in order: %s', ...
            proof.name, listed);
    end
  end
  try
    takes = nargin(fun);
  catch
    takes = -1;                                 % a built-in function of Octave: not known
  end
  if takes >= 0 && takes ~= n && takes ~= 1
    error('englib:InvalidInput', ['guard: the function takes %d inputs, and the proof "%s" has ' ...
          '%d: %s'], takes, proof.name, n, listed);
  end
  text = func2str(fun);
  if strncmp(text, '@(', 2)
    own = strtrim(strsplit(text(3:find(text == ')', 1) - 1), ','));
    if isequal(sort(own), sort(proof.inputs)) && ~isequal(own, proof.inputs)
      error('englib:InvalidInput', ['guard: the function takes its inputs in the order %s, and ' ...
            'the proof "%s" in the order %s'], strjoin(own, ', '), proof.name, listed);
    end
  end
end
