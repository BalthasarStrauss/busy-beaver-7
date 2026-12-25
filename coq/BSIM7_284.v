(* BSIM7_284.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63851666263091 ops=34904712 p=12 *)
Lemma bsim_284_00 : halts (TM_from_str "1RB1LF_1RC0RB_0RD0RG_0LE---_0LA0RA_1LE1LG_0LF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34904728). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=134692121983289 ops=45272490 p=12 *)
Lemma bsim_284_01 : halts (TM_from_str "1RB1RA_1RC0RD_0LD0RA_1LG1LE_0LC0LF_0RA1LC_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45272506). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=427230705288 ops=48743248 p=12 *)
Lemma bsim_284_02 : halts (TM_from_str "1RB0RG_1LC0RG_1RF1LD_0LE---_0LF0RF_0LB1RF_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.
