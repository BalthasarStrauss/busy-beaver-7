(* BSIM7_287.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 287) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12216621138 ops=557661 p=12 *)
Lemma bsim_287_00 : halts (TM_from_str "1RB0LC_1RC0RB_1LD---_1LE1LD_1RF0LD_0RA1RG_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 557677). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12216621138 ops=557661 p=12 *)
Lemma bsim_287_01 : halts (TM_from_str "1RB0LC_1RC1RB_1LD---_1LE1LD_1RF0LD_0RA1RG_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 557677). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51541312558 ops=559249 p=12 *)
Lemma bsim_287_02 : halts (TM_from_str "1RB1RF_0RC0RB_0RD---_1LD0LE_1RA1LE_0RA1RG_0LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 559265). vm_cast_no_check (eq_refl (Some true)). Qed.
