(* BSIM7_2817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5709231322320 ops=35258439 p=3 *)
Lemma bsim_2817_00 : halts (TM_from_str "1RB0RB_1RC1RG_0LD1RA_1LE1RD_1RA0RF_---1LC_1RE0RA") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 35258455). vm_cast_no_check (eq_refl (Some true)). Qed.
