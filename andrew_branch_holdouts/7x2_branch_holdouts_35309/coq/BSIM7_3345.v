(* BSIM7_3345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87013638015514 ops=29877750 p=12 *)
Lemma bsim_3345_00 : halts (TM_from_str "1RB1RG_1LC0RF_0RD0LC_0LE1RG_1LA1LF_1RE0RC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29877766). vm_cast_no_check (eq_refl (Some true)). Qed.
