(* BSIM7_064.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 64) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30065625152 ops=326003 p=12 *)
Lemma bsim_064_00 : halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625142 ops=326003 p=12 *)
Lemma bsim_064_01 : halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625150 ops=326003 p=12 *)
Lemma bsim_064_02 : halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.
