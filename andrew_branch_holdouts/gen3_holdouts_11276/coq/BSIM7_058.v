(* BSIM7_058.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 58) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30065625165 ops=326003 p=12 *)
Lemma bsim_058_00 : halts (TM_from_str "1RB1LD_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LF0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625157 ops=326003 p=12 *)
Lemma bsim_058_01 : halts (TM_from_str "1RB1LD_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LG0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625159 ops=326003 p=12 *)
Lemma bsim_058_02 : halts (TM_from_str "1RB1LD_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1RF0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.
