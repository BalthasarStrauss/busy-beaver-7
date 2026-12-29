(* BSIM7_371.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31779153737 ops=693282 p=12 *)
Lemma bsim_371_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE0RG_0LB1RA_1RA1RC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31779153739 ops=693282 p=12 *)
Lemma bsim_371_01 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE0RG_0LB1RA_1RA1RC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38134518727 ops=693282 p=12 *)
Lemma bsim_371_02 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE1RG_0LB1RA_1LD1RC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.
