(* BSIM7_9644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54227503667 ops=27247298 p=12 *)
Lemma bsim_9644_00 : halts (TM_from_str "1RB1RF_0LC1LE_1RD1LB_0RE0RD_---1RF_1LG0RA_1LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27247314). vm_cast_no_check (eq_refl (Some true)). Qed.
