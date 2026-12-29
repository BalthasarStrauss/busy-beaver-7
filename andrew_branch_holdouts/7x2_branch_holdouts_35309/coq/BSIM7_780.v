(* BSIM7_780.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153905718807 ops=1526277 p=12 *)
Lemma bsim_780_00 : halts (TM_from_str "1RB0LA_1RC1RG_0LD0LE_1RE1LA_1LA0RF_1RD1RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905718803 ops=1526277 p=12 *)
Lemma bsim_780_01 : halts (TM_from_str "1RB0LA_1RC1RG_0LD0LE_1RE1LA_1LG0RF_1RD1RA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153906199267 ops=1526277 p=12 *)
Lemma bsim_780_02 : halts (TM_from_str "1RB0LA_1RC1RG_0LD0LE_1RE1LA_1LG0RF_1RD1RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.
