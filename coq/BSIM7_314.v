(* BSIM7_314.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=190242894439 ops=58668642 p=12 *)
Lemma bsim_314_00 : halts (TM_from_str "1RB1LF_0LC0RB_0RA0LD_1RE---_1LF1LG_1LA0LE_0RF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58668658). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=98194696845 ops=59776408 p=12 *)
Lemma bsim_314_01 : halts (TM_from_str "1RB1RB_1LC1RE_0RB1LD_1LC0LB_0RF1RA_0LG1RF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59776424). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=294530141118491 ops=61852882 p=9 *)
Lemma bsim_314_02 : halts (TM_from_str "1RB0LA_0RC0RG_1RD0LE_0RE1RE_1LE1RF_1RA1LF_---0LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 61852898). vm_cast_no_check (eq_refl (Some true)). Qed.
