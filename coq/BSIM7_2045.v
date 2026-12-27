(* BSIM7_2045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=10145646678060 ops=29360278 p=12 *)
Lemma bsim_2045_00 : ~ halts (TM_from_str "1RB0RG_1LC0LB_1RD0LB_0RA1LE_0RD0RF_---1RC_1LC1RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 29360294). vm_cast_no_check (eq_refl (Some false)). Qed.
