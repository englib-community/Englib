function varargout = callguarded(proof, fun, args)
%CALLGUARDED  Call FUN if its inputs are in the proved ranges (internal, see guard of englib.Proof).
  for k = 1:numel(args)
    if isstruct(args{k}) || isa(args{k}, 'table')
      englib.internal.inputsof(proof, args);    % a field that is missing: say so
      for f = proof.inputs, args{k}.(f{1}) = rounded(args{k}.(f{1}), proof.arithmetic); end
    else
      args{k} = rounded(args{k}, proof.arithmetic);
    end
  end
  englib.internal.insideranges(proof, englib.internal.inputsof(proof, args));
  if nargout > 0
    [varargout{1:nargout}] = fun(args{:});
  else
    fun(args{:});                               % it may have no output
    if exist('ans', 'var'), varargout{1} = ans; end
  end
end

function x = rounded(x, arithmetic)             % the number that the function reads
  if ~isnumeric(x), return, end                 % refused later
  if strcmp(arithmetic, 'binary32'), x = single(x);
  elseif strcmp(arithmetic, 'binary64') || isinteger(x), x = double(x);
  end
end
