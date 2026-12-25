(* BSIM7_652.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37124583972841 ops=28022324 p=8 *)
Lemma bsim_652_00 : halts (TM_from_str "1RB---_0RC1LD_1LD1RE_1LB0LD_1RA1RF_0RG1LG_0LB1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28022340). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=37124579253205 ops=28022324 p=8 *)
Lemma bsim_652_01 : halts (TM_from_str "1RB---_0RC1LD_1LD1RE_1LB0LD_1RA1RF_0RG1RE_0LB1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28022340). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=84972125138 ops=28051834 p=12 *)
Lemma bsim_652_02 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_1LE0RF_1LC1LA_0RG0RC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28051850). vm_cast_no_check (eq_refl (Some true)). Qed.
