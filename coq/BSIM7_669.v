(* BSIM7_669.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 669) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15509170371315 ops=20248556 p=5 *)
Lemma bsim_669_00 : halts (TM_from_str "1RB1RF_1RC0RA_1LD1RD_0RF1RE_0LA1RF_1LG0RB_---0LE") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 20248572). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=127245954160204 ops=20306528 p=12 *)
Lemma bsim_669_01 : halts (TM_from_str "1RB1RD_1RC1RB_1LA1RF_---0RE_0LF1RE_1LG0RA_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70368781929319 ops=20322167 p=10 *)
Lemma bsim_669_02 : halts (TM_from_str "1RB0RD_1LC---_1LE0LD_1LC1RB_1RF1RC_1RG0RG_0RA0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20322183). vm_cast_no_check (eq_refl (Some true)). Qed.
