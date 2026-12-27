function buildToolbox(folder, version, output)
% Makes the MATLAB toolbox Englib.mltbx from the files that packages/stage_matlab.py staged.
%
%   buildToolbox('OUT/matlab/toolbox', '0.9.4', 'OUT/Englib-0.9.4.mltbx')
%
% It needs MATLAB R2023a or later (matlab.addons.toolbox.ToolboxOptions); the toolbox itself is for
% R2016b or later. It publishes nothing. NOT TESTED YET: it was written from the documentation,
% without MATLAB. .github/workflows/matlab.yml runs it.

  % The identifier of this toolbox, a UUID made once: it must stay the same in all releases, so that
  % MATLAB recognises a new version.
  identifier = '0ab6e8dd-706b-412e-ae87-eed9333bade0';

  folder = char(folder);
  if exist(fullfile(folder, '+englib', '+internal', 'release.m'), 'file') ~= 2
    error('buildToolbox: %s is not the folder that packages/stage_matlab.py made', folder);
  end
  options = matlab.addons.toolbox.ToolboxOptions(folder, identifier);
  options.ToolboxName = 'Englib';
  options.ToolboxVersion = char(version);
  options.Summary = 'Checks engineering calculations with proofs verified by Lean';
  if isprop(options, 'Description')
    options.Description = ['A certificate from any program is accepted or refused ' ...
        '(englib.require), a stored proof guards the calls of a function (englib.loadProof), and ' ...
        'ordinary results of linear systems, vibration, design formulas, linear programs and ' ...
        'differential equations are checked in one line. The toolbox holds no programs: run ' ...
        'englib.setup once to download the checker.'];
  end
  options.AuthorName = 'The Englib contributors';
  options.AuthorCompany = 'Alter Ego Engineering';
  options.MinimumMatlabRelease = 'R2016b';
  options.ToolboxMatlabPath = {folder, fullfile(folder, 'examples', 'matlab')};
  options.ToolboxGettingStartedGuide = fullfile(folder, 'GettingStarted.m');
  options.OutputFile = char(output);
  matlab.addons.toolbox.packageToolbox(options);
end
