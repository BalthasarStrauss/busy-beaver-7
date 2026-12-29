(* BSIM7_1000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203905810885 ops=1993401 p=12 *)
Lemma bsim_1000_00 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1993417). vm_cast_no_check (eq_refl (Some true)). Qed.
