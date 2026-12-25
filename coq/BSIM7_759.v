(* BSIM7_759.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21056198491952 ops=37591706 p=12 *)
Lemma bsim_759_00 : halts (TM_from_str "1RB1LB_0RC0LB_0LD0RF_1LE1RF_0LA1RA_1RG---_0RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37591722). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38428686444707 ops=37596641 p=9 *)
Lemma bsim_759_01 : halts (TM_from_str "1RB1LA_0RC1RF_1RD1RG_1RE0LC_1LF0LE_0RA0LE_0RA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37596657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=172905819943810 ops=37606387 p=12 *)
Lemma bsim_759_02 : halts (TM_from_str "1RB0RA_1LC1RA_0RD1LC_1RC0LE_1LF---_0LG1RB_0LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37606403). vm_cast_no_check (eq_refl (Some true)). Qed.
