import Ubiquitous
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Reject any public project theorem whose proof depends on an axiom outside
Lean's standard classical foundations. This also rejects proof placeholders. -/

open Lean Elab Command

elab "#audit_project_theorems" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (name, info) in env.constants.toList do
    if (`Ubiquitous).isPrefixOf name then
      if info matches .axiomInfo _ then
        throwError "Unexpected project axiom: {name}"
    if ((`Ubiquitous).isPrefixOf name) || ((`IspMinimal).isPrefixOf name) then
      if info matches .thmInfo _ then
        let axioms ← collectAxioms name
        for a in axioms do
          unless allowed.contains a do
            throwError "Theorem {name} depends on {a}"
        count := count + 1
  if count == 0 then throwError "No theorems were audited"
  logInfo m!"Checked axiom dependencies of {count} project and upstream theorems."

#print axioms Ubiquitous.theoremA
#print axioms Ubiquitous.theoremB_of_transitive
#print axioms Ubiquitous.theoremB
#print axioms Ubiquitous.theoremC
#print axioms Ubiquitous.theoremA_polish
#print axioms Ubiquitous.theoremB_sot
#print axioms Ubiquitous.theoremC_ball
#print axioms Ubiquitous.transitive_adjoint_iff
#print axioms Ubiquitous.transitive_affine_iff
#print axioms Ubiquitous.CommonAlgebra.commute_iff_of_mem_wotAlg
#print axioms Ubiquitous.CommonAlgebra.exists_consecutive_decomposition

#audit_project_theorems
