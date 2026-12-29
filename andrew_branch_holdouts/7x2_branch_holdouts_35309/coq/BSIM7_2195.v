(* BSIM7_2195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6933274906542 ops=10390683 p=12 *)
Lemma bsim_2195_00 : halts (TM_from_str "1RB1LG_0RC0LC_1LD1RE_1RE0LF_1LB0RE_1RE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 10390699). vm_cast_no_check (eq_refl (Some true)). Qed.
