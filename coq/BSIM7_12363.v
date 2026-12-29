(* BSIM7_12363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66459381072152 ops=34414654 p=12 *)
Lemma bsim_12363_00 : halts (TM_from_str "1RB1LF_1RC1RA_1RD0LE_1RE---_1LF0RA_1LB0LG_0LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34414670). vm_cast_no_check (eq_refl (Some true)). Qed.
