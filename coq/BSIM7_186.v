(* BSIM7_186.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51498803304 ops=75833706 p=11 *)
Lemma bsim_186_00 : halts (TM_from_str "1RB---_1RC1LB_1RD1RF_1LE1RA_1LB0LE_1LC1RG_0LB0RC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 75833722). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=294235465655186 ops=83589162 p=12 *)
Lemma bsim_186_01 : halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0RE0RD_0LA1RF_1LD0RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 83589178). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=295918760505 ops=86333648 p=12 *)
Lemma bsim_186_02 : halts (TM_from_str "1RB0LC_0LC1LE_1RD0RD_1LB0RF_1RD0LA_---0RG_1LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86333664). vm_cast_no_check (eq_refl (Some true)). Qed.
