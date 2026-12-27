(* BSIM7_9034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84828335285 ops=41404907 p=12 *)
Lemma bsim_9034_00 : halts (TM_from_str "1RB0RG_0LC1LC_1RD1LB_0RE0RF_1RF0LC_0LC0RA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41404923). vm_cast_no_check (eq_refl (Some true)). Qed.
