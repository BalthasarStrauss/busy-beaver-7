(* BSIM7_1367.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40696683062215 ops=22981389 p=12 *)
Lemma bsim_1367_00 : halts (TM_from_str "1RB0RG_0LC0LE_---0RD_1RE0RB_1LF1RA_1LA0LF_1RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22981405). vm_cast_no_check (eq_refl (Some true)). Qed.
