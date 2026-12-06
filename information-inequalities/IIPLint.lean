import IIP

/-! Mathlib's environment linters, except `docBlame`, since not every declaration has a docstring.
The linters only see imported modules, so first check that `IIP` imports every file. -/

open Lean in
run_cmd
  let env ← getEnv
  for path in ← System.FilePath.walkDir "IIP" do
    if path.extension == some "lean" then
      let mod ← moduleNameOfFileName path none
      unless (env.getModuleIdx? mod).isSome do
        throwError "IIP does not import {mod}"

#lint only checkType defsWithUnderscore deprecatedNoSince impossibleInstance nonClassInstance
  simpComm simpNF structureInType subsetDotNotationLinter synTaut tacticAlt tacticDocs
  unusedArguments unusedHavesSuffices in IIP
