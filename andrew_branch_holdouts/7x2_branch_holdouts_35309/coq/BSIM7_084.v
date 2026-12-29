(* BSIM7_084.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 84) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18469785752 ops=385725 p=12 *)
Lemma bsim_084_00 : halts (TM_from_str "1RB0RB_1RC---_1LD1LC_1RE0LC_1RA1RF_1RD1RG_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385741). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13231017652 ops=386614 p=12 *)
Lemma bsim_084_01 : halts (TM_from_str "1RB0LA_0RC0LA_1LC1RD_0RE1LA_1RF0LA_1RA0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 386630). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13231017652 ops=386614 p=12 *)
Lemma bsim_084_02 : halts (TM_from_str "1RB0LA_0RC0LA_1LC1RD_0RE1LE_1RF0LA_1RA0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 386630). vm_cast_no_check (eq_refl (Some true)). Qed.
