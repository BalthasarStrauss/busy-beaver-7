(* BSIM7_610.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153908121141 ops=1486251 p=12 *)
Lemma bsim_610_00 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_---0LE_1RF0LE_1RG1RD_0LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153908601607 ops=1486251 p=12 *)
Lemma bsim_610_01 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_---1LA_1RF0LE_1RG1RD_0LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184688496187 ops=1486251 p=12 *)
Lemma bsim_610_02 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_0LC1RB_1RF0LE_0RD1RG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.
