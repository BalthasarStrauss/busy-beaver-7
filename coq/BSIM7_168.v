(* BSIM7_168.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203957337410 ops=74687632 p=12 *)
Lemma bsim_168_00 : halts (TM_from_str "1RB1LD_1RC0LF_1LD1LD_1LA0RE_1LF1RD_0LG1RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74687648). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=844425450241375 ops=76677354 p=12 *)
Lemma bsim_168_01 : halts (TM_from_str "1RB1LF_1LC0LA_0RD1RD_1RE1LD_1LB0RC_1LG1LE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 76677370). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=295878526377 ops=86333492 p=12 *)
Lemma bsim_168_02 : halts (TM_from_str "1RB0LF_0RC1RD_1LA0RD_1LD1RE_1RC1LB_---0LG_1RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86333508). vm_cast_no_check (eq_refl (Some true)). Qed.
