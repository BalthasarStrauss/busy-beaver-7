(* BSIM7_2768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20350451726 ops=32794901 p=6 *)
Lemma bsim_2768_00 : halts (TM_from_str "1RB0RF_1LC0LD_0LD1LB_1RD1RE_0LG0RA_1RB1LD_---0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32794917). vm_cast_no_check (eq_refl (Some true)). Qed.
