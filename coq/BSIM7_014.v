(* BSIM7_014.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301568597544 ops=24883587 p=12 *)
Lemma bsim_014_00 : halts (TM_from_str "1RB0RF_1LC1RG_1RE0LD_1LC0LB_0RA0LA_1RC0RB_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24883603). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=9735433713537 ops=25172760 p=12 *)
Lemma bsim_014_01 : halts (TM_from_str "1RB0LA_0LB1LC_1LD0RF_0LE0RA_1LF0LA_1RC1LG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301591526251 ops=25172760 p=12 *)
Lemma bsim_014_02 : halts (TM_from_str "1RB1LG_1LC0RA_0LF0RD_1LE0LD_1LC0RB_1LA0LD_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
