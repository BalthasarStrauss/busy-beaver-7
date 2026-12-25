(* BSIM7_830.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52396291076229 ops=41348102 p=8 *)
Lemma bsim_830_00 : halts (TM_from_str "1RB1LE_1LC0RC_1RD1LA_1LA1RF_0LA1LE_1RG0RD_---1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41348118). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=175922028228396 ops=41384117 p=8 *)
Lemma bsim_830_01 : halts (TM_from_str "1RB1RA_1LC0RG_0LD0RD_0LE1LC_1RF1LD_1RA---_1LD1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41384133). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156163518117622 ops=41411843 p=12 *)
Lemma bsim_830_02 : halts (TM_from_str "1RB1RD_1LC1RF_1LD0LC_1RE0LC_0RG0LB_0LA---_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41411859). vm_cast_no_check (eq_refl (Some true)). Qed.
