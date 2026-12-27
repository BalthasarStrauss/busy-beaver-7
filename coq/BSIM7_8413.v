(* BSIM7_8413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68978698377855 ops=39639663 p=12 *)
Lemma bsim_8413_00 : halts (TM_from_str "1RB1RA_1LC0RC_1RE0RD_1RB1LB_0RG0LF_1RC0LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39639679). vm_cast_no_check (eq_refl (Some true)). Qed.
