(* BSIM7_11840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145678209916 ops=29360278 p=12 *)
Lemma bsim_11840_00 : halts (TM_from_str "1RB1RE_1LC0LB_1RD0LB_0RA1LE_0LG0RF_0RD1RC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29360294). vm_cast_no_check (eq_refl (Some true)). Qed.
