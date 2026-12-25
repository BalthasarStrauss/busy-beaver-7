(* BSIM7_865.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144988802736 ops=22322915 p=8 *)
Lemma bsim_865_00 : halts (TM_from_str "1RB1RE_0RC1LB_1LD0RC_0LE---_1RG0LF_0LC1RD_0RA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22322931). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33913853021509 ops=22466231 p=12 *)
Lemma bsim_865_01 : halts (TM_from_str "1RB0RA_1LC1LE_0LD1LC_1RA1LB_0LF1RF_1LD0LG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22466247). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50535525732615 ops=22571798 p=12 *)
Lemma bsim_865_02 : halts (TM_from_str "1RB---_1LC0LC_1LD1LC_0RE1LB_1RA1RF_0RG1RD_0LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22571814). vm_cast_no_check (eq_refl (Some true)). Qed.
