(* BSIM7_054.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 54) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117551880557964 ops=51638072 p=12 *)
Lemma bsim_054_00 : halts (TM_from_str "1RB0RG_1LC1LB_1LD0LB_1RE1RF_---1LD_1RE1RA_0RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51638088). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=144404250310 ops=51795265 p=12 *)
Lemma bsim_054_01 : halts (TM_from_str "1RB0RF_0LC1LF_---1LD_1LE1RF_1RA1RF_1LB0RG_1RF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51795281). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=2181981419885284 ops=52119497 p=11 *)
Lemma bsim_054_02 : halts (TM_from_str "1RB0LD_1RC1LB_1LA0RF_1RG1LE_0RE1LC_0RG1RA_0RC---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 52119513). vm_cast_no_check (eq_refl (Some true)). Qed.
