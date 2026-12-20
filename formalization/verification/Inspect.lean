/-
Adapted for the one-input system from Haibo Lu's four-dimensional STLC
formalization (Apache-2.0). See SOURCES.md and THIRD-PARTY-APACHE-2.0.txt.
-/
import ScalarSTLC

/-!
Read-only, after the build. Check the complete project module list, then traverse
declarations from the kernel environment, including type and proof dependencies.
No inspection code is imported by either theorem.
-/
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let kernel := env.toKernelEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let fromProject := fun n : Name => (`ScalarSTLC).isPrefixOf n
  let expected := #[
    `ScalarSTLC, `ScalarSTLC.AC, `ScalarSTLC.Approximation, `ScalarSTLC.Audit,
    `ScalarSTLC.Bang, `ScalarSTLC.Basic, `ScalarSTLC.Coverage, `ScalarSTLC.Density,
    `ScalarSTLC.Energy, `ScalarSTLC.Exclusion, `ScalarSTLC.Jet, `ScalarSTLC.Legs,
    `ScalarSTLC.Lift, `ScalarSTLC.Loops, `ScalarSTLC.Model, `ScalarSTLC.Operations,
    `ScalarSTLC.Paper, `ScalarSTLC.Profile, `ScalarSTLC.ProfileBounds, `ScalarSTLC.Scaled,
    `ScalarSTLC.Steering, `ScalarSTLC.Tangency, `ScalarSTLC.Targets, `ScalarSTLC.Weight,
    `ScalarSTLC.Wellposed]
  let mut roots : NameHashSet := {}
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if !fromProject modName then continue
    unless expected.contains modName do throwError "Unexpected project module {modName}"
    modules := modules + 1
    let data := env.header.moduleData[i]!
    let imports := (data.imports.map (·.module)).filter (· != `Init)
    unless imports.all (fun m => fromProject m || (`Mathlib).isPrefixOf m) do
      throwError "Unexpected import of {modName} in {imports}"
    if (modName == `ScalarSTLC.Model || modName == `ScalarSTLC.Paper) && !imports.all ((`Mathlib).isPrefixOf ·) then
      throwError "Unexpected specification import {imports}"
    let mut count : Nat := 0
    for name in data.constNames do
      let some info := kernel.find? name | throwError "Unknown declaration {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial then
        throwError "Unexpected project declaration {name}"
      if info.isTheorem then count := count + 1
      roots := roots.insert name
    theorems := theorems + count
    IO.println s!"{modName}: {data.constNames.size} declarations, {count} theorem entries, imports {imports}"
  unless modules == expected.size do throwError "Unexpected project module count {modules}"
  let main := #[`ScalarSTLC.theorem_1_1, `ScalarSTLC.finite_jet_counterexample,
    `ScalarSTLC.Paper.check, `ScalarSTLC.no_analytic_order, `ScalarSTLC.wellPosed_X,
    `ScalarSTLC.wellPosed_Y, `ScalarSTLC.smooth_barrier, `ScalarSTLC.Regular.exact_time,
    `ScalarSTLC.two_points, `ScalarSTLC.jet_iff, `ScalarSTLC.mixed_iff]
  for name in main do
    unless roots.contains name do throwError "Missing {name}"
  IO.println s!"Project: {modules} modules, {roots.size} distinct declarations, {theorems} theorem entries"
  let mut todo := roots.toArray
  let mut seen : NameHashSet := {}
  let mut used : NameHashSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := kernel.find? name | throwError "Missing transitive dependency {name}"
    if info.isUnsafe || info.isPartial then throwError "Non-kernel dependency {name}"
    if info.isAxiom then
      unless allowed.contains name do throwError "Unexpected dependency {name}"
      used := used.insert name
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  IO.println s!"Transitive kernel declarations visited: {seen.size}"
  IO.println s!"Axiom union: {used.toArray.qsort Name.lt}"
  IO.println "PASS"
