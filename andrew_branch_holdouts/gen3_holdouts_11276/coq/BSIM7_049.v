(* BSIM7_049.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 49) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30065625146 ops=326003 p=12 *)
Lemma bsim_049_00 : halts (TM_from_str "1RB0RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625146 ops=326003 p=12 *)
Lemma bsim_049_01 : halts (TM_from_str "1RB0RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625152 ops=326003 p=12 *)
Lemma bsim_049_02 : halts (TM_from_str "1RB0RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.
