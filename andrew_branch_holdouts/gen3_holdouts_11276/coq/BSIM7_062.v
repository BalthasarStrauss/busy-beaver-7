(* BSIM7_062.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 62) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=30065625136 ops=326003 p=12 *)
Lemma bsim_062_00 : ~ halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LE0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=30065625175 ops=326003 p=12 *)
Lemma bsim_062_01 : halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=30065625136 ops=326003 p=12 *)
Lemma bsim_062_02 : ~ halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0RA0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some false)). Qed.
