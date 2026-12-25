(* BSIM7_646.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36136689018 ops=26164533 p=12 *)
Lemma bsim_646_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RE1LD_1LE1LC_1RF1LA_0RG1LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164549). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54975630822414 ops=26297635 p=8 *)
Lemma bsim_646_01 : halts (TM_from_str "1RB0RE_0RC0LE_1LD1RG_1LE0LD_1RC1LF_0LD---_0LG0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26297651). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43600378112304 ops=26310297 p=12 *)
Lemma bsim_646_02 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_0LC0LE_0LF---_0LB0RG_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26310313). vm_cast_no_check (eq_refl (Some true)). Qed.
