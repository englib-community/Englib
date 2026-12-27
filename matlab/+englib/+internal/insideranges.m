function insideranges(proof, x)
%INSIDERANGES  Raise englib:OutsideProof unless all the values are in the proved ranges (internal).
%   X is a cell array with the values of each input.
  for k = 1:numel(x)
    ok = englib.internal.inrange(x{k}, proof.low(k), proof.high(k));
    if all(ok(:)) && ~isempty(ok), continue, end
    if isempty(ok)
      error('englib:OutsideProof', '%s is empty: nothing is proved for this call ("%s")', ...
            proof.inputs{k}, proof.name);
    end
    at = find(~ok, 1);
    v = x{k}(at);
    place = '';
    if ~isscalar(ok), place = sprintf('(%d)', at); end
    if ~isfinite(v), shown = sprintf('%g', v);
    elseif ~isreal(v), shown = num2str(v);
    else
      for digits = 6:9                          % the shortest text of a single
        shown = sprintf('%.*g', digits, v);
        if ~isa(v, 'single') || single(str2double(shown)) == v, break, end
      end
      if ~isa(v, 'single'), shown = strjoin(englib.internal.shortest(v)); end
    end
    ends = englib.internal.shortest([proof.low(k), proof.high(k)]);
    error('englib:OutsideProof', ['%s%s = %s is outside the proved range, %s to %s: nothing is ' ...
          'proved for this call ("%s")'], proof.inputs{k}, place, shown, ends{:}, proof.name);
  end
end
