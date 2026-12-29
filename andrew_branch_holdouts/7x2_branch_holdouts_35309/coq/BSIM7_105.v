(* BSIM7_105.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16151883938 ops=433832 p=4 *)
Lemma bsim_105_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RG_0RF---_0LG0LD_1RA0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433848). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16151883939 ops=433832 p=4 *)
Lemma bsim_105_01 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RG_0RF---_0LG0LD_1RA1LC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433848). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=16151883934 ops=433832 p=4 *)
Lemma bsim_105_02 : ~ halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RG_0RF---_0LG0LD_1RA1LD") c0.
Proof. apply (accel_nonhalts _ 4 (N.to_nat 200000) 433848). vm_cast_no_check (eq_refl (Some false)). Qed.
