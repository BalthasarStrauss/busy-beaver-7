(* BSIM7_342.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 342) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43878936066 ops=75761140 p=12 *)
Lemma bsim_342_00 : halts (TM_from_str "1RB---_1RC0RD_1LD1RG_1RE0LD_0RF0RB_0LC1RB_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75761156). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=177684287571 ops=85069102 p=12 *)
Lemma bsim_342_01 : halts (TM_from_str "1RB1LF_0RC0RG_0LD0RA_1RE---_1LA0LB_0LA1RG_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 85069118). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=238916159794918 ops=87802574 p=12 *)
Lemma bsim_342_02 : halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1LF0LE_0RA0LF_0LG0LD_0RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 87802590). vm_cast_no_check (eq_refl (Some true)). Qed.
