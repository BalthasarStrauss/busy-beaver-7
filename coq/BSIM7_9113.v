(* BSIM7_9113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54227448645 ops=26166416 p=12 *)
Lemma bsim_9113_00 : halts (TM_from_str "1RB0LE_1RC1LC_1LD1RF_0RE0RB_0RF1LA_1RG1RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
