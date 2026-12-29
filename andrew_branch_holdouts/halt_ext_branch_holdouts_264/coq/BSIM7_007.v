(* BSIM7_007.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15306873927 ops=457581 p=12 *)
Lemma bsim_007_00 : halts (TM_from_str "1RB1LF_1LC0RE_0LD0LB_0RA0LB_0RD1RG_1LA---_0RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 457597). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15306873914 ops=457581 p=12 *)
Lemma bsim_007_01 : halts (TM_from_str "1RB1LF_1LC0RE_0LD0LB_0RA0LB_0RD1RG_1LA---_0RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 457597). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15306873918 ops=457581 p=12 *)
Lemma bsim_007_02 : halts (TM_from_str "1RB1LF_1LC0RE_0LD0LB_0RA0LB_0RD1RG_1LA---_0RD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 457597). vm_cast_no_check (eq_refl (Some true)). Qed.
