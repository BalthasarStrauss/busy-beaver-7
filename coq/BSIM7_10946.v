(* BSIM7_10946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53352792954790 ops=46219117 p=12 *)
Lemma bsim_10946_00 : halts (TM_from_str "1RB0RD_1LC0RA_1LC1RA_1RE0LG_0RF1RC_1LC---_1LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46219133). vm_cast_no_check (eq_refl (Some true)). Qed.
