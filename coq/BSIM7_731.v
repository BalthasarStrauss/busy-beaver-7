(* BSIM7_731.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891245347900 ops=24851926 p=12 *)
Lemma bsim_731_00 : halts (TM_from_str "1RB1LC_1LA1LD_0RD1RB_0LE1RE_1RF0LB_1RG---_1LG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24851942). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301633560964 ops=24883587 p=12 *)
Lemma bsim_731_01 : halts (TM_from_str "1RB0RF_1LC1RG_1RD0LB_0RA0LE_1LC0RF_1RC0RE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24883603). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301591526279 ops=25172760 p=12 *)
Lemma bsim_731_02 : halts (TM_from_str "1RB1LG_1LC0RA_0LD0RD_1LA0LE_1LF0LA_1LC0RB_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
