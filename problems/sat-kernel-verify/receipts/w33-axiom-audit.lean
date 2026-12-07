import Lean
import SchneewolfMath.Sat.VdW3

#check SchneewolfMath.Sat.vdw3_3
#print axioms SchneewolfMath.Sat.vdw3_3
#print axioms SchneewolfMath.Sat.w33_27_unsat
#print axioms SchneewolfMath.Sat.encodeVdW3_3_sound

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (c, info) in env.constants.toList do
    unless info matches .axiomInfo _ do continue
    let some idx := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if (`SchneewolfMath).isPrefixOf mod then
      logError m!"custom axiom declared: {c}"
  let names := [``SchneewolfMath.Sat.w33_cnf_eq, ``SchneewolfMath.Sat.w33Chunks_unsat,
    ``SchneewolfMath.Sat.w33_27_unsat, ``SchneewolfMath.Sat.vdw3_3_upper,
    ``SchneewolfMath.Sat.vdw3_3_least, ``SchneewolfMath.Sat.W3_3_spec,
    ``SchneewolfMath.Sat.vdw3_3_ge, ``SchneewolfMath.Sat.vdw3_3]
  for c in names do
    let axs ← collectAxioms c
    let extra := axs.filter (fun a => !std.contains a)
    unless extra.isEmpty do logError m!"nonstandard axioms: {c}: {extra.toList}"
    logInfo m!"{c}: {axs.toList}"
  logInfo m!"checked {names.length} offline W(3,3) headlines and declaration census"
