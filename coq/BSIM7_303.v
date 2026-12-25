(* BSIM7_303.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=598093387229 ops=48018738 p=12 *)
Lemma bsim_303_00 : halts (TM_from_str "1RB0LF_0LC1RB_1LA0RD_1RE0RC_0RB1LD_0LG---_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018754). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=683579505800 ops=48110405 p=12 *)
Lemma bsim_303_01 : halts (TM_from_str "1RB0LC_1RC0RF_0LD---_0LE1LA_0LB1RE_1RG1RD_0RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=768892311404 ops=48110405 p=12 *)
Lemma bsim_303_02 : halts (TM_from_str "1RB1RD_1LC1LD_1LF1RD_0LE0RE_0LC0RA_1RA0LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.
