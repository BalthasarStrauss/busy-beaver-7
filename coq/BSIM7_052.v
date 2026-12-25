(* BSIM7_052.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 52) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=427194026657 ops=49138428 p=12 *)
Lemma bsim_052_00 : halts (TM_from_str "1RB1LE_0LC1RF_1RD0RC_1LA0RC_0LF---_0LG1LA_0LD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49138444). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=132216441603 ops=49809959 p=12 *)
Lemma bsim_052_01 : halts (TM_from_str "1RB1LC_1RC1RG_1LA0RD_0LA1RE_---0LF_1LB1RG_0RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49809975). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128737302708 ops=50124187 p=12 *)
Lemma bsim_052_02 : halts (TM_from_str "1RB0RC_1LC0RF_0LD1LB_1RE1LC_0RB1LF_1RE1RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 50124203). vm_cast_no_check (eq_refl (Some true)). Qed.
