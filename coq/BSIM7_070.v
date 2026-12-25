(* BSIM7_070.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 70) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97297572487 ops=66489195 p=12 *)
Lemma bsim_070_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RA1LD_0LE---_0LF1LF_0LB1RG_0LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66489211). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=97374771451 ops=66489195 p=12 *)
Lemma bsim_070_01 : halts (TM_from_str "1RB1RD_1LC0RG_1RA1LD_0LE---_0LF1LF_0LB1RF_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66489211). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=466529461227 ops=66846813 p=12 *)
Lemma bsim_070_02 : halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA0RF_1RD0RG_0RD0LA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66846829). vm_cast_no_check (eq_refl (Some true)). Qed.
