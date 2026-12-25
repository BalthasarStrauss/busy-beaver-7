(* BSIM7_212.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 212) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891245347910 ops=25633732 p=12 *)
Lemma bsim_212_00 : halts (TM_from_str "1RB0LE_1RC---_1LC0RD_0RG1RE_1LF1LG_0RC1LD_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633748). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=144461262927251 ops=36705412 p=11 *)
Lemma bsim_212_01 : halts (TM_from_str "1RB0LE_0RC1LB_1RD1RC_1LA0RF_1LA1RE_1RB0RG_---0LB") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 36705428). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=22407679681930 ops=37544063 p=12 *)
Lemma bsim_212_02 : halts (TM_from_str "1RB0LC_1LA1RD_0LD0LE_1RE1RF_0RA0LA_1RG---_0RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37544079). vm_cast_no_check (eq_refl (Some true)). Qed.
