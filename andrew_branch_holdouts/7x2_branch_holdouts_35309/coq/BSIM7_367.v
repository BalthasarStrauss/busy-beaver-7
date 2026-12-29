(* BSIM7_367.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31779153739 ops=693282 p=12 *)
Lemma bsim_367_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RF_1RD1LA_1RE1RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44490393153 ops=693282 p=12 *)
Lemma bsim_367_01 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LC0RF_1RD1LA_1LB1RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38135028163 ops=693282 p=12 *)
Lemma bsim_367_02 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LC0RF_1RD1LA_1RE1RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.
