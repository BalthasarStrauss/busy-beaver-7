(* BSIM7_884.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33057145122968 ops=29684431 p=10 *)
Lemma bsim_884_00 : halts (TM_from_str "1RB1RA_1LC0RA_1RE1LD_0LC1LF_0LF---_1LD1LG_1RB0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29684447). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27441776765331 ops=29850333 p=12 *)
Lemma bsim_884_01 : halts (TM_from_str "1RB0RE_1RC1RB_0RD0RF_1LE0RF_1LA1LD_0RG0LD_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850349). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34220853190 ops=29974433 p=6 *)
Lemma bsim_884_02 : halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1RA1LF_1LD1LF_1RG0LA_1RA0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29974449). vm_cast_no_check (eq_refl (Some true)). Qed.
