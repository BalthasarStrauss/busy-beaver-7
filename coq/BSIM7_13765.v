(* BSIM7_13765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13843282895615 ops=21478371 p=9 *)
Lemma bsim_13765_00 : halts (TM_from_str "1RB0RF_0LC1RG_1RE0RD_1RC1LG_1LF1RA_1LC0LF_0LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21478387). vm_cast_no_check (eq_refl (Some true)). Qed.
