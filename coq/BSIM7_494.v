(* BSIM7_494.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=212028634839374 ops=70659370 p=10 *)
Lemma bsim_494_00 : halts (TM_from_str "1RB0LB_1LC0RF_---1LD_0LE1LG_1LA1LD_0RG1RF_1LD1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 70659386). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=111748825334765 ops=71989436 p=12 *)
Lemma bsim_494_01 : halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LB1LB_1RF---_1RB0RG_0RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71989452). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=542877303280316 ops=74135486 p=12 *)
Lemma bsim_494_02 : halts (TM_from_str "1RB0RE_1RC1LG_1LD---_0RF1RA_0RF1RD_1LG0LB_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74135502). vm_cast_no_check (eq_refl (Some true)). Qed.
