(* BSIM7_113.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97258935564 ops=65961549 p=12 *)
Lemma bsim_113_00 : halts (TM_from_str "1RB0LD_1LC1RE_0RA0LD_1LA0LD_0RF---_0RC1RG_0RA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65961565). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=97258901979 ops=66489195 p=12 *)
Lemma bsim_113_01 : halts (TM_from_str "1RB0RA_1LC0RA_1RB1LD_0LE---_0LF1LG_0LB0RA_0LB1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66489211). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=444063644009520 ops=67496653 p=12 *)
Lemma bsim_113_02 : halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_0RE0RA_1RA1LA_0LD0RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67496669). vm_cast_no_check (eq_refl (Some true)). Qed.
