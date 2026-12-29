(* BSIM7_368.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 368) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31779663146 ops=693282 p=12 *)
Lemma bsim_368_00 : halts (TM_from_str "1RB0LA_1RC0RC_0LD0LE_---1LA_1LA0RF_1RG1RA_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38135319252 ops=693282 p=12 *)
Lemma bsim_368_01 : halts (TM_from_str "1RB0LA_1RC0RC_1LD0LE_---0RC_1LA0RF_1RG1RA_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31779663147 ops=693282 p=12 *)
Lemma bsim_368_02 : halts (TM_from_str "1RB0LA_1RC0RG_0LD0LE_1RE1LA_1LA0RF_1RD1RA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.
