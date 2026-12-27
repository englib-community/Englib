classdef Proof
%PROOF  A stored proof: what was proved about a function, and for which inputs.
%   englib.loadProof makes it. Type its name to see the claim, the ranges, and what the proof
%   assumes.
%
%   Methods
%     f = proof.guard(@fun)      fun, which can then only be called inside the proved ranges
%     proof.require(x1, x2, ...) an error unless the inputs are inside
%     ok = proof.covers(x1, ...) true where the inputs are inside
%
%   Properties
%     name, claim   texts, such as 'pump' and 'normal > alarm'
%     inputs        the names of the inputs, in order (a cell array)
%     low, high     the proved ranges, both ends included: one double for each input. A double is
%                   in the exact range if and only if it is between these two.
%     lowExact, highExact   the exact ends, as texts such as '5033165/16777216'
%     arithmetic    'real' (rounding is not covered), a number format such as 'binary32' (single)
%                   or 'binary64' (double), or 'integers'
%     evidence      what the proof assumes and you must check by other means (a cell array)
%     subject       a SHA-256 of all that was proved
%     file          where it was read
%
%   The inputs of guard, require and covers are given in one of these ways:
%     (flow, vibration)         one argument for each input, in order. Arrays are allowed: each
%                               element must be inside.
%     ([flow; vibration])       one vector with a number for each input
%     (s)                       a struct with a field for each input, or a table with a variable for
%                               each (tables only in MATLAB)
%
%   NaN, infinities and complex numbers are never inside.
%
%   See also englib.loadProof, englib.require.
  properties (SetAccess = private)
    name
    claim
    inputs
    low
    high
    lowExact
    highExact
    arithmetic
    evidence
    subject
    file
  end

  methods
    function proof = Proof(data)
      % Made by englib.loadProof, after the checks.
      for f = fieldnames(data)'
        proof.(f{1}) = data.(f{1});
      end
    end

    function f = guard(proof, fun, names)
      %GUARD  A function that can only be called inside the proved ranges.
      %   f = proof.guard(@fun) gives a function handle. f(x1, x2, ...) runs fun(x1, x2, ...) and
      %   gives its outputs if the inputs are in the proved ranges. Otherwise it raises
      %   englib:OutsideProof, and fun does not run.
      %
      %   fun takes one argument for each input, in the order of proof.inputs, or one vector, struct
      %   or table that holds them all (see "help englib.Proof").
      %
      %   Precision. If the proof is about 'binary32', the inputs are first rounded to single, and
      %   those of 'binary64' to double. Then they are compared and given to fun: so the guard looks
      %   at the numbers that fun reads, and a fun with weights of class single computes in single.
      %   Integers are converted to double. The proof covers the operations as fun does them only as
      %   far as proof.evidence says. For example, a matrix product may use fused multiply-add,
      %   which gives other last digits than separate products and sums.
      %
      %   A swap of two inputs is noticed when fun is an anonymous function with the names of the
      %   inputs, @(flow, vibration) ..., or with a third argument:
      %     f = proof.guard(@fun, {'flow', 'vibration'});
      fun = englib.internal.tochar(fun);
      if ischar(fun), fun = str2func(fun); end
      if ~isa(fun, 'function_handle')
        error('englib:InvalidInput', 'guard: give a function handle, such as @network');
      end
      if nargin < 3, names = {}; end
      englib.internal.samenames(proof, fun, names);
      f = @(varargin) englib.internal.callguarded(proof, fun, varargin);
    end

    function require(proof, varargin)
      %REQUIRE  An error unless the inputs are in the proved ranges.
      %   proof.require(x1, x2, ...) raises englib:OutsideProof, which names the first input that is
      %   outside. The numbers are compared as they are, without rounding them first.
      englib.internal.insideranges(proof, englib.internal.inputsof(proof, varargin));
    end

    function ok = covers(proof, varargin)
      %COVERS  Whether the inputs are in the proved ranges.
      %   ok = proof.covers(x1, x2, ...) is true or false. With arrays, which have one size or are
      %   scalars, it is an array of this size: true where all inputs are inside.
      %
      %   Example: the rows of a table that the proof covers
      %     inside = T(pump.covers(T), :);
      x = englib.internal.inputsof(proof, varargin);
      ok = true;
      for k = 1:numel(x)
        here = englib.internal.inrange(x{k}, proof.low(k), proof.high(k));
        if ~isscalar(ok) && ~isscalar(here) && ~isequal(size(ok), size(here))
          error('englib:InvalidInput', 'covers: the arrays have different sizes');
        end
        ok = ok & here;
      end
    end

    function disp(proof)
      %DISP  Show the claim, the ranges, and what the proof assumes.
      fprintf('  Stored proof "%s": %s\n  for all\n', proof.name, proof.claim);
      wide = max(cellfun(@numel, proof.inputs));
      ends = @(v) englib.internal.shortest(v);
      low = ends(proof.low);
      high = ends(proof.high);
      for k = 1:min(numel(proof.inputs), 20)
        fprintf('    %-*s  from %s to %s\n', wide, proof.inputs{k}, low{k}, high{k});
      end
      if k < numel(proof.inputs), fprintf('    ... (%d inputs)\n', numel(proof.inputs)); end
      fprintf('  Arithmetic: %s\n', proof.arithmetic);
      if ~isempty(proof.evidence)
        fprintf('  Not proved, to check by other means:\n');
        fprintf('    - %s\n', proof.evidence{:});
      end
    end
  end
end
