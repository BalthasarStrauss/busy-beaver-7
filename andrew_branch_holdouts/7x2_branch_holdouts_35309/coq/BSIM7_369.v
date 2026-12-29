(* BSIM7_369.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 369) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31779663155 ops=693282 p=12 *)
Lemma bsim_369_00 : halts (TM_from_str "1RB0LA_1RC0RG_0LD0LE_1RE1LA_1LA0RF_1RD1RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31779663145 ops=693282 p=12 *)
Lemma bsim_369_01 : halts (TM_from_str "1RB0LA_1RC0RG_0LD0LE_1RE1LA_1LA0RF_1RD1RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31779663145 ops=693282 p=12 *)
Lemma bsim_369_02 : halts (TM_from_str "1RB0LA_1RC1RG_0LD0LE_1RE1LA_1LA0RF_1RD1RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.
