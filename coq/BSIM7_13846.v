(* BSIM7_13846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21183731937484 ops=22586389 p=12 *)
Lemma bsim_13846_00 : halts (TM_from_str "1RB0RF_1RC0LB_0RD1RA_1LE1RA_1LB1RG_1RE0LC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22586405). vm_cast_no_check (eq_refl (Some true)). Qed.
