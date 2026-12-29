(* BSIM7_955.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 955) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123132710990 ops=1707759 p=12 *)
Lemma bsim_955_00 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LG_1LE1RB_0RF0LE_0LD1RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1707775). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123131750087 ops=1707761 p=12 *)
Lemma bsim_955_01 : halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_0RE1RB_1RF---_0LB1RD_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1707777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123131750073 ops=1707761 p=12 *)
Lemma bsim_955_02 : halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_0RE1RB_1RF---_0LB1RD_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1707777). vm_cast_no_check (eq_refl (Some true)). Qed.
