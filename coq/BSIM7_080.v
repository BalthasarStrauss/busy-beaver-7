(* BSIM7_080.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 80) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=494552519417 ops=75806621 p=12 *)
Lemma bsim_080_00 : halts (TM_from_str "1RB1RC_1LC1LD_1LE0LD_1LC1RF_1RB0RB_0RA1RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75806637). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=371007476833 ops=75806621 p=12 *)
Lemma bsim_080_01 : halts (TM_from_str "1RB1RE_1RC1RF_0LD1LD_1RF1LE_1LD0LB_0RA1RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75806637). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=370970255659 ops=75806621 p=12 *)
Lemma bsim_080_02 : halts (TM_from_str "1RB1RF_1LC1RF_1LD0LB_1RE1LC_---1LA_0RG0RE_1RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75806637). vm_cast_no_check (eq_refl (Some true)). Qed.
