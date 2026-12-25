(* BSIM7_870.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668402528938 ops=24227658 p=12 *)
Lemma bsim_870_00 : halts (TM_from_str "1RB0LE_1LC1RG_1LA0RD_1LB1RE_1LF0RA_---0LD_1RB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24227674). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34223567791797 ops=24479015 p=12 *)
Lemma bsim_870_01 : halts (TM_from_str "1RB0LB_1RC0RA_1LD1RE_1LB0LD_0RB1RF_1RG---_1RB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24479031). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44020866746865 ops=24604420 p=10 *)
Lemma bsim_870_02 : halts (TM_from_str "1RB0RF_1RC1LG_1LD1LE_---1LE_1LF0LB_1RA1RF_0LD1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24604436). vm_cast_no_check (eq_refl (Some true)). Qed.
