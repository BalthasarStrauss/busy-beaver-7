(* BSIM7_523.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12715325517 ops=1037366 p=12 *)
Lemma bsim_523_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC0RG_0LC1LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1037382). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12715325535 ops=1037366 p=12 *)
Lemma bsim_523_01 : halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC0RG_0LC1LF_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1037382). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12715325517 ops=1037366 p=12 *)
Lemma bsim_523_02 : halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1RG_0LC1LF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1037382). vm_cast_no_check (eq_refl (Some true)). Qed.
