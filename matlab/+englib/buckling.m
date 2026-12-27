function r = buckling(K, KG, varargin)
%BUCKLING  Prove that a structure is stable up to a load factor, and locate the buckling factors.
%   At the load factor mu the stiffness is K - mu*KG, where KG is the geometric stiffness of the
%   reference load.
%
%   englib.buckling(K, KG) proves that the structure is stable just below the first buckling
%   factor, and locates this factor.
%   englib.buckling(K, KG, 'factor', 2.5) proves that it is stable for every factor up to 2.5.
%
%   Other options
%     'required'  a factor that must be covered, such as that of a standard
%     'count'     how many buckling factors to locate (default 1)
%     'shapes'    true: also check the buckling shapes
%     'strict'    false: give the answer in place of an error if the claim is not proved
%
%   r = englib.buckling(...) gives the answer as a struct (see englib.solve). r.value holds the
%   computed factors.
%
%   Example
%     K = [20 -10; -10 10];  KG = [4 -2; -2 2];
%     englib.buckling(K, KG, 'factor', 2.5)
%
%   This function runs Python: see englib.solve, also for the error identifiers.
%
%   See also eig, englib.solve, englib.frequencies.
  option = englib.internal.options({'factor', 'count', 'shapes', 'required', 'strict'}, ...
                                   varargin, 'englib.buckling');
  n = size(K, 1);
  args = struct('K', {englib.internal.matrixrows(K, 'K', [], n)}, ...
                'KG', {englib.internal.matrixrows(KG, 'KG', n, n)});
  if isfield(option, 'shapes'), option.shapes = logical(option.shapes); end
  out = englib.internal.pythoncheck('buckling', args, option, nargout == 0);
  if nargout > 0, r = out; end
end
