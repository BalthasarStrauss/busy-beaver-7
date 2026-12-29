(* BSIM7_040.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 40) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5076519160 ops=273402 p=12 *)
Lemma bsim_040_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0LB0RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 273418). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=5076519154 ops=273402 p=12 *)
Lemma bsim_040_01 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0LB0RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 273418). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=5076519158 ops=273402 p=12 *)
Lemma bsim_040_02 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0LB0RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 273418). vm_cast_no_check (eq_refl (Some true)). Qed.
