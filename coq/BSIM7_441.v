(* BSIM7_441.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 441) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113216628617338 ops=22269410 p=10 *)
Lemma bsim_441_00 : halts (TM_from_str "1RB0RE_1RC0LB_1LD0RD_1RA1LB_0RG1RF_1LB1LA_---0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22269426). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20973672903962 ops=25551542 p=8 *)
Lemma bsim_441_01 : halts (TM_from_str "1RB1LG_1LC0RF_1LA0LD_0RE1LC_1LB---_0RB1RF_1LC1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25551558). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54162941557 ops=27219582 p=12 *)
Lemma bsim_441_02 : halts (TM_from_str "1RB0RC_1RC0LD_1LD1RF_0LE1RA_1RA0LF_1LG1LD_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27219598). vm_cast_no_check (eq_refl (Some true)). Qed.
