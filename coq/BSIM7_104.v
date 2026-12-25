(* BSIM7_104.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=717712669773162 ops=74847547 p=12 *)
Lemma bsim_104_00 : halts (TM_from_str "1RB0LG_1LC0RD_0LC1LA_0LA0RE_1RF0RE_0RB---_0LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74847563). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=607790074442701 ops=79672692 p=12 *)
Lemma bsim_104_01 : halts (TM_from_str "1RB0RD_1LC0RA_0RD0LB_1RA0LE_0LF---_1RG0LF_1LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 79672708). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=439055018584 ops=82294488 p=12 *)
Lemma bsim_104_02 : halts (TM_from_str "1RB0LE_0RC1RC_1RD0RA_1LA0LB_1RF1LE_0RG0RD_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 82294504). vm_cast_no_check (eq_refl (Some true)). Qed.
