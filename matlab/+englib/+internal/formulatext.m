function [text, values] = formulatext(formula, ranges)
%FORMULATEXT  The text of a formula that is a text or an anonymous function (internal).
%   VALUES are the RANGES together with the variables that the anonymous function has kept, such as
%   b in @(x) x + b. Raises englib:InvalidInput if the text does not give the same numbers.
  formula = englib.internal.tochar(formula);
  if ~isstruct(ranges) || ~isscalar(ranges)
    error('englib:InvalidInput', ['the ranges are a struct with a field for each input, such ' ...
          'as struct(''w'', [20e3 25e3], ''L'', 6)']);
  end
  values = ranges;
  if ischar(formula), text = formula; return, end
  if ~isa(formula, 'function_handle')
    error('englib:InvalidInput', 'a formula is a text or an anonymous function');
  end
  text = func2str(formula);
  if ~strncmp(text, '@(', 2)
    error('englib:InvalidInput', ['write the formula as a text, ''w*L^2/8'', or as an ' ...
          'anonymous function, @(w, L) w*L^2/8: that of @%s cannot be read'], text);
  end
  finish = find(text == ')', 1);
  names = strtrim(strsplit(text(3:finish-1), ','));
  text = strtrim(text(finish+1:end));
  kept = functions(formula);
  if isfield(kept, 'workspace') && ~isempty(kept.workspace), kept = kept.workspace{1};
  else, kept = struct();
  end
  for f = setdiff(fieldnames(kept)', names)
    if ~isfield(values, f{1}) && isnumeric(kept.(f{1})) && isscalar(kept.(f{1}))
      values.(f{1}) = kept.(f{1});
    end
  end
  missing = setdiff(names, fieldnames(values));
  if ~isempty(missing)
    error('englib:InvalidInput', 'the input %s needs a range', strjoin(missing, ', '));
  end
  % The text must be the function: compare them at both ends of the ranges.
  all = fieldnames(values)';
  again = str2func(['@(' strjoin(all, ', ') ') ' text]);
  for pick = {@min, @max}
    at = cellfun(@(f) double(pick{1}(values.(f))), all, 'UniformOutput', false);
    given = cellfun(@(f) double(pick{1}(values.(f))), names, 'UniformOutput', false);
    if ~isequaln(again(at{:}), formula(given{:}))
      error('englib:InvalidInput', ['the anonymous function does not compute what its text ' ...
            'says (%s): write the formula as a text'], text);
    end
  end
end
