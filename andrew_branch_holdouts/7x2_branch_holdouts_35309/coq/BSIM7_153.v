(* BSIM7_153.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12388482303 ops=477864 p=12 *)
Lemma bsim_153_00 : halts (TM_from_str "1RB---_1RC0LE_1LD1RG_0LE0LD_1RF1RC_0LC0LA_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477880). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12388482303 ops=477864 p=12 *)
Lemma bsim_153_01 : halts (TM_from_str "1RB---_1RC0LE_1LD1RG_0LE0LD_1RF1RC_0LC1LA_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477880). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12388126707 ops=477864 p=12 *)
Lemma bsim_153_02 : halts (TM_from_str "1RB---_1RC0LE_1LD1RG_0LE0LD_1RF1RC_0RB0LA_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477880). vm_cast_no_check (eq_refl (Some true)). Qed.
