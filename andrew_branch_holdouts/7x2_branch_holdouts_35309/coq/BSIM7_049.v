(* BSIM7_049.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 49) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16118696768 ops=317830 p=12 *)
Lemma bsim_049_00 : halts (TM_from_str "1RB---_0LC1LB_1LD1RC_1LE0LE_1RF1LG_1LB0RE_0RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 317846). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16118696764 ops=317830 p=12 *)
Lemma bsim_049_01 : halts (TM_from_str "1RB---_1LC1RB_1LD0LD_1RE1LG_1LF0RD_0LB1LF_0RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 317846). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625163 ops=326003 p=12 *)
Lemma bsim_049_02 : halts (TM_from_str "1RB---_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LA0RG_1RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.
