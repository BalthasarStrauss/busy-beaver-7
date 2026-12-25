(* BSIM7_605.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 605) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222070892166 ops=59803675 p=12 *)
Lemma bsim_605_00 : halts (TM_from_str "1RB1LA_0LC1LB_1LF1LD_1RE0RB_1LA1RD_1RG1RE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59803691). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=187413833299 ops=59910220 p=12 *)
Lemma bsim_605_01 : halts (TM_from_str "1RB---_1LC1RF_1LD0LB_1LE1LG_1LA1RF_0RB0RE_0LC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59910236). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=187469715068 ops=59938888 p=12 *)
Lemma bsim_605_02 : halts (TM_from_str "1RB1LF_1RC0RA_1RD1RG_1RE1LF_1LD---_0LA0LD_0RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59938904). vm_cast_no_check (eq_refl (Some true)). Qed.
