(* BSIM7_319.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 319) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16291586393 ops=622775 p=12 *)
Lemma bsim_319_00 : halts (TM_from_str "1RB---_1RC1LE_0LD0RC_0RB1LD_0LF1LG_1LB1RF_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23709504694 ops=628424 p=6 *)
Lemma bsim_319_01 : halts (TM_from_str "1RB---_1RC1RA_0RD1RB_1RE0RD_1RF0RB_1LG0LF_1RD0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 628440). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35631001105 ops=629859 p=12 *)
Lemma bsim_319_02 : halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1LE1LD_1RF0LC_0LA0RG_1RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 629875). vm_cast_no_check (eq_refl (Some true)). Qed.
