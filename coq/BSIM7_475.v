(* BSIM7_475.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790807215811 ops=23042101 p=12 *)
Lemma bsim_475_00 : halts (TM_from_str "1RB0LE_1LC0RB_1LF1RD_0RA1LD_1LF---_1LG1LF_0LD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33891245347914 ops=25633738 p=12 *)
Lemma bsim_475_01 : halts (TM_from_str "1RB0LE_1RC---_1LC0RD_0RG1RE_1LF1LG_0LB1LD_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633754). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=109659539319706 ops=33407829 p=12 *)
Lemma bsim_475_02 : halts (TM_from_str "1RB1RF_1LC0RA_0LD0LC_1RD0RE_1LF---_0LB1RG_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33407845). vm_cast_no_check (eq_refl (Some true)). Qed.
