import Lean
import PalindromicPrimes
import TernaryPowers
import TernaryUnitOrder
import RootsOf41
import Square
import Cuboid
import UnionClosed
import GracefulTrees
import Brocard
import ErdosMoser
import OddPerfect
import Giuga

open Lean Elab Command

/- Inspect theorem dependencies in each directly imported proof module. -/
run_cmd do
  let env ← getEnv
  let trusted := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Array ModuleIdx := #[]
  for imp in env.imports do
    if imp.module != `Init && imp.module != `Lean then
      let some idx := env.getModuleIdx? imp.module
        | throwError "missing module {imp.module}"
      modules := modules.push idx
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if info.isTheorem then
      if let some idx := env.getModuleIdxFor? name then
        if modules.contains idx then
          for ax in (← collectAxioms name) do
            unless trusted.contains ax do
              throwError "{name} depends on {ax}"
          count := count + 1
  if count == 0 then throwError "no theorem declarations audited"
  logInfo m!"Checked axiom dependencies for {count} theorem declarations in {modules.size} proof modules."
