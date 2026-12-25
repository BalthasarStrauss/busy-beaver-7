(* BSIM7_499.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 499) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110562015268 ops=20899414 p=12 *)
Lemma bsim_499_00 : halts (TM_from_str "1RB1LB_1LC0LA_1LG0RD_1RE1LD_---1RF_1RC1RB_1LF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20899430). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29145315250 ops=21092631 p=12 *)
Lemma bsim_499_01 : halts (TM_from_str "1RB0LB_1RC1RF_0RD1RG_1LE1RD_0LA0LA_1LA0LB_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21092647). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29176112109 ops=21105679 p=12 *)
Lemma bsim_499_02 : halts (TM_from_str "1RB1RG_0LC0RD_0RF1LA_0LE1RD_1RC0RF_1LB1RA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21105695). vm_cast_no_check (eq_refl (Some true)). Qed.
