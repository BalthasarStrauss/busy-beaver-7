(* BSIM7_137.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 137) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10819938234 ops=472274 p=8 *)
Lemma bsim_137_00 : halts (TM_from_str "1RB0RA_0LC0RC_---1RD_0LE1RA_1LF1LE_1RC1LG_0LF0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 472290). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10819938233 ops=472274 p=8 *)
Lemma bsim_137_01 : halts (TM_from_str "1RB0RA_0LC0RC_---1RD_0LE1RA_1LF1LE_1RC1LG_1LC0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 472290). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18675824925 ops=472302 p=12 *)
Lemma bsim_137_02 : halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_0RE1RF_0LF0LC_1RA---_1RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 472318). vm_cast_no_check (eq_refl (Some true)). Qed.
