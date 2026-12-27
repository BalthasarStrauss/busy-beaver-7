(* BSIM7_2451.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45429722882878 ops=33854665 p=12 *)
Lemma bsim_2451_00 : halts (TM_from_str "1RB0RD_1LC0RF_1LD1LC_1RE0LC_0RG1RA_0RA1RB_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33854681). vm_cast_no_check (eq_refl (Some true)). Qed.
