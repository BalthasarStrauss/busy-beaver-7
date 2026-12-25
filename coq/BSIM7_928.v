(* BSIM7_928.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75059937865666 ops=25398243 p=12 *)
Lemma bsim_928_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LE1LD_1LC1RG_1LA0LG_0LD---_1RB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25398259). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52605584912 ops=25633862 p=12 *)
Lemma bsim_928_01 : halts (TM_from_str "1RB0RE_0RC1RG_1LD0LG_1RD0LE_1RF1LE_---1RB_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46834688357450 ops=25717960 p=12 *)
Lemma bsim_928_02 : halts (TM_from_str "1RB---_1RC0RB_0LD1LE_1LF0RE_1LC1LA_1LG0LC_0RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25717976). vm_cast_no_check (eq_refl (Some true)). Qed.
