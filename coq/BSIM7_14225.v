(* BSIM7_14225.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14225) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200162444101190 ops=20505244 p=12 *)
Lemma bsim_14225_00 : halts (TM_from_str "1RB1RD_1RC1RE_1LD0RD_0RA1LE_1LF0LF_0LG1LB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505260). vm_cast_no_check (eq_refl (Some true)). Qed.
