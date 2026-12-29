(* BSIM7_373.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31779663143 ops=693282 p=12 *)
Lemma bsim_373_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE0RG_0LA0LB_1RA1RC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31779663145 ops=693282 p=12 *)
Lemma bsim_373_01 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE0RG_0LA0LB_1RA1RC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31779663153 ops=693282 p=12 *)
Lemma bsim_373_02 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE0RG_0LA0LB_1RA1RC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.
