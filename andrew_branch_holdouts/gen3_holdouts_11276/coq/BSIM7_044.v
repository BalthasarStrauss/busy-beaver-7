(* BSIM7_044.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 44) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30065625146 ops=326003 p=12 *)
Lemma bsim_044_00 : halts (TM_from_str "1RB0RC_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LE0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625145 ops=326003 p=12 *)
Lemma bsim_044_01 : halts (TM_from_str "1RB0RC_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RG0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=30065625136 ops=326003 p=12 *)
Lemma bsim_044_02 : ~ halts (TM_from_str "1RB0RC_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LA0RA_---0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some false)). Qed.
