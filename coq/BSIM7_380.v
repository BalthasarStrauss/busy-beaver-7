(* BSIM7_380.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=309181744482 ops=52704750 p=12 *)
Lemma bsim_380_00 : halts (TM_from_str "1RB1RA_0LC0RC_0LD1LC_1LA0LE_1RE0RF_1RB0RG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52704766). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=194727331205 ops=56381870 p=12 *)
Lemma bsim_380_01 : halts (TM_from_str "1RB1RF_1LC0LG_1LD0LB_1RE1LF_0RA1RE_1LD0LE_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56381886). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=307848541231 ops=75203390 p=12 *)
Lemma bsim_380_02 : halts (TM_from_str "1RB0LD_1LB1RC_1LF1RD_1LE1LA_0RF1LE_---1RG_0RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75203406). vm_cast_no_check (eq_refl (Some true)). Qed.
