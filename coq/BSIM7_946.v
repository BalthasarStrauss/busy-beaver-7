(* BSIM7_946.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32325132224595 ops=33681215 p=12 *)
Lemma bsim_946_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD1RD_1LA1RE_0RA0RF_0RG1LE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33681231). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34212244108 ops=33830235 p=10 *)
Lemma bsim_946_01 : halts (TM_from_str "1RB0RF_1LC1RB_1RE0LD_1LE1LD_1LB0RA_---0RG_0LC0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33830251). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=86396724427686 ops=34268608 p=12 *)
Lemma bsim_946_02 : halts (TM_from_str "1RB0LC_0RC1RG_1RD0RE_1LE0RF_0LA0LE_1LB1LA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34268624). vm_cast_no_check (eq_refl (Some true)). Qed.
