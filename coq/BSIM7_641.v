(* BSIM7_641.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54080253386313 ops=23574352 p=12 *)
Lemma bsim_641_00 : halts (TM_from_str "1RB1LA_0LC1LE_1RE1RD_1RC0RD_0LA1RF_0RG0LB_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23574368). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=59579930433833 ops=23675138 p=12 *)
Lemma bsim_641_01 : halts (TM_from_str "1RB0RF_1LC0RA_0LF1LD_0RE1LD_---0LB_1RG0RA_1RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23675154). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41426567106 ops=23770865 p=12 *)
Lemma bsim_641_02 : halts (TM_from_str "1RB1RD_0RC1RA_1LD0LA_0LE0RF_1RA1LE_1RG0RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23770881). vm_cast_no_check (eq_refl (Some true)). Qed.
