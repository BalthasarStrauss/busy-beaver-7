(* BSIM7_258.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14694810777 ops=521182 p=12 *)
Lemma bsim_258_00 : halts (TM_from_str "1RB0RF_1LC0LD_0LD1LC_0RE0LC_1RA0LF_0LG0RC_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 521198). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14694810776 ops=521182 p=12 *)
Lemma bsim_258_01 : halts (TM_from_str "1RB0RF_1LC0LD_0LD1LC_0RE0LC_1RA0RG_0LG0RC_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 521198). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14694810777 ops=521182 p=12 *)
Lemma bsim_258_02 : halts (TM_from_str "1RB0RF_1LC0LD_0LD1LC_0RE0LC_1RA1LF_0LG0RC_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 521198). vm_cast_no_check (eq_refl (Some true)). Qed.
