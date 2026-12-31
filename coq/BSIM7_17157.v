(* BSIM7_17157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9437512134156 ops=23818619 p=12 *)
Lemma bsim_17157_00 : halts (TM_from_str "1RB1LF_0LC0RD_0LF1LA_1RE1LF_1RC1RG_1RB0LF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23818635). vm_cast_no_check (eq_refl (Some true)). Qed.
