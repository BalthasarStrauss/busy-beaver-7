(* BSIM7_318.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12218777152 ops=622775 p=12 *)
Lemma bsim_318_00 : halts (TM_from_str "1RB---_1LC1RB_1RE1LD_0LB1LG_1RF0RE_0LC0RE_0LD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12218777145 ops=622775 p=12 *)
Lemma bsim_318_01 : halts (TM_from_str "1RB---_1LC1RB_1RE1LD_0LB1LG_1RF0RE_0LC0RE_0LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16291586393 ops=622775 p=12 *)
Lemma bsim_318_02 : halts (TM_from_str "1RB---_1RC1LE_0LD0RC_0RB1LD_0LF1LG_1LB1RF_0LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.
