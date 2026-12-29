(* BSIM7_1775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1414046787613 ops=5564504 p=12 *)
Lemma bsim_1775_00 : halts (TM_from_str "1RB0LF_0RC0LD_0RD1RB_1RE1RG_0LA0LB_1LE1LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 5564520). vm_cast_no_check (eq_refl (Some true)). Qed.
