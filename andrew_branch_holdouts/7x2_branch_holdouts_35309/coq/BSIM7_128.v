(* BSIM7_128.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10760016543 ops=451641 p=12 *)
Lemma bsim_128_00 : halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_0LA---_0LA0LE_1LB0RG_0RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760158615 ops=451641 p=12 *)
Lemma bsim_128_01 : halts (TM_from_str "1RB1LE_0RC1RB_1LD1RF_0RA---_0LA0LE_1LB0RG_0RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13962545922 ops=453774 p=12 *)
Lemma bsim_128_02 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RB_1RE0LD_1RF1LE_0RG0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 453790). vm_cast_no_check (eq_refl (Some true)). Qed.
