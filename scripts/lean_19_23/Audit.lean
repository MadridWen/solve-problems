import Lean
import Lean.Replay
import ColumnTilings
import SixRows
import SixRowWords
import SixRowBoards
import SixRowPal
import SixRowOrbits
import SixRowCounts
import SevenRows
import SevenRowBoards
import HexagonGeometry
import Hexagon
import HexagonParallel
import HexagonCongruence
import HexagonModel
import HexagonBridgeT
import HexagonBridgeParallel
import HexagonBridge
import OddGreedy
import OddDensity
import NodeKayles
import NodeKaylesFork
import SixRowPalCounts
import SixRowCrossingClasses

open Lean Elab Command

/- Check every theorem, including private helpers and generated theorems.
Replay safe declarations in an environment without the research modules. -/
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let builtins := #[`Init, `Std, `Lean, `Lean.Replay]
  let mut modules : Array ModuleIdx := #[]
  for item in env.imports do
    unless builtins.contains item.module do
      let some idx := env.getModuleIdx? item.module
        | throwError "Missing proof module {item.module}"
      modules := modules.push idx
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains idx then
        if info.isTheorem then
          for ax in (← collectAxioms name) do
            unless allowed.contains ax do
              throwError "{name} depends on {ax}"
          theorems := theorems + 1
        decls := decls.insert name info
  if theorems == 0 then throwError "No theorems found"
  let base ← liftIO <| importModules #[{module := `Std}, {module := `Lean}, {module := `Lean.Replay}] {}
  let _ ← liftIO <| Environment.replay decls base
  logInfo m!"Kernel replay passed for {modules.size} modules; audited {theorems} theorem declarations."
