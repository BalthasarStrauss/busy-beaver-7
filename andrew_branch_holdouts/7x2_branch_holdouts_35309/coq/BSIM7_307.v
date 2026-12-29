(* BSIM7_307.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16290887089 ops=599472 p=12 *)
Lemma bsim_307_00 : halts (TM_from_str "1RB1LA_1LC1RF_0LD0LC_0RE1RB_1RF0RB_0RA1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 599488). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15910620377 ops=605561 p=12 *)
Lemma bsim_307_01 : halts (TM_from_str "1RB---_0RC1LA_1RD0LF_1RE0RB_1LC0RG_0LC1LF_1RG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 605577). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15910620384 ops=605564 p=12 *)
Lemma bsim_307_02 : halts (TM_from_str "1RB---_1LB0LC_1LD0RF_1LE1LG_1RC0LB_0RC1RF_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 605580). vm_cast_no_check (eq_refl (Some true)). Qed.
