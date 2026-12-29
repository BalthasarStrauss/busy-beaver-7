(* BSIM7_072.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 72) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30065625149 ops=326003 p=12 *)
Lemma bsim_072_00 : halts (TM_from_str "1RB1RG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LG0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625147 ops=326003 p=12 *)
Lemma bsim_072_01 : halts (TM_from_str "1RB1RG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RF0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625147 ops=326003 p=12 *)
Lemma bsim_072_02 : halts (TM_from_str "1RB1RG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RG0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.
