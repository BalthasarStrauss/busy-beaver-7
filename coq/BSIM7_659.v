(* BSIM7_659.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=185993879340415 ops=29932591 p=12 *)
Lemma bsim_659_00 : halts (TM_from_str "1RB---_0RC0LE_1RD1RE_0LB1RG_1LF0RA_1RG0LF_1RC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29932607). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47773797228358 ops=30232878 p=12 *)
Lemma bsim_659_01 : halts (TM_from_str "1RB1RF_0RC0LG_0RD1LF_1LD0RE_---1RF_1RA0RB_1LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30232894). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47019148609455 ops=30254034 p=12 *)
Lemma bsim_659_02 : halts (TM_from_str "1RB0RA_0RC0RA_0LD0LG_1LE0RG_1RA0LF_0RG1LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254050). vm_cast_no_check (eq_refl (Some true)). Qed.
