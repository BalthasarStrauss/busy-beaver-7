(* BSIM7_084.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 84) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=30065625230 ops=326006 p=12 *)
Lemma bsim_084_00 : ~ halts (TM_from_str "1RB0LE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RF0RA_---0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 326022). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=30066149555 ops=326008 p=12 *)
Lemma bsim_084_01 : ~ halts (TM_from_str "1RB1LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LF0RA_---0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 326024). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=30066149567 ops=326010 p=12 *)
Lemma bsim_084_02 : ~ halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LF0RA_---0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 326026). vm_cast_no_check (eq_refl (Some false)). Qed.
