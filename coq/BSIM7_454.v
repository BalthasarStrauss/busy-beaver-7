(* BSIM7_454.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125574922886 ops=48019096 p=12 *)
Lemma bsim_454_00 : halts (TM_from_str "1RB1LD_1LC0LC_1LA1RA_0RG1LE_1LC1RF_0LD0RE_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019112). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1025214508385 ops=49600207 p=9 *)
Lemma bsim_454_01 : halts (TM_from_str "1RB0LA_1LC0RE_1LF0LD_1RA1RC_0RC---_0RF0RG_1RA1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 49600223). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=133312810476 ops=49974932 p=12 *)
Lemma bsim_454_02 : halts (TM_from_str "1RB1RC_1LC1RF_0RA1LD_1LB0LE_1LA1RC_1RB0RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49974948). vm_cast_no_check (eq_refl (Some true)). Qed.
