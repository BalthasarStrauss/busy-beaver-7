(* BSIM7_751.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32325121155855 ops=33681215 p=12 *)
Lemma bsim_751_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD1RD_1LA1RE_0RA0RF_0RG0LB_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33681231). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51083986543 ops=33890790 p=12 *)
Lemma bsim_751_01 : halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1LE0LA_1LF1LA_1RG1RB_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33890806). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=87639819171216 ops=34342108 p=7 *)
Lemma bsim_751_02 : halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_0RA0RG_0RC1RF_0LC---_1RB0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
