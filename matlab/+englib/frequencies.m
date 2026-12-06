function r = frequencies(K, M, varargin)
%FREQUENCIES  Locate the natural frequencies (Hz) of M*x'' + K*x = 0.
%   englib.frequencies(K, M)                       % the first 3, each within 1e-6
%   englib.frequencies(K, M, 'above', 2)           % and all above 2 Hz
%   englib.frequencies(K, M, 'avoid', [4.5 5.5])   % and none in 4.5-5.5 Hz (one band a row)
%   Options: 'count' (how many to locate, 0 for none), 'shapes' (true: check the mode
%   shapes too), 'strict'. The answer's value holds the computed frequencies.
  args = struct('K', {englib.rows(K)}, 'M', {englib.rows(M)});
  [args, strict] = englib.options(args, varargin);
  if isfield(args, 'avoid'), args.avoid = englib.rows(args.avoid); end
  if isfield(args, 'count'), args.count = sprintf('%d', args.count); end
  out = englib.call('frequencies', args, strict);
  if nargout == 0, englib.show(out); else, r = out; end
end
