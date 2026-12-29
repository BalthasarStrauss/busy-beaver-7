(* BSIM7_024.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 24) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13235289491 ops=300567 p=12 *)
Lemma bsim_024_00 : halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1LB1RE_0RB1RF_1RG0RD_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13235289490 ops=300567 p=12 *)
Lemma bsim_024_01 : halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1LB1RE_0RC1RF_1RG0RD_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13235289490 ops=300567 p=12 *)
Lemma bsim_024_02 : halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1LB1RE_1RC1RF_1RG0RD_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.
