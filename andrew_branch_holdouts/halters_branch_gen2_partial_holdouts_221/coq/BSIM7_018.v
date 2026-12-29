(* BSIM7_018.v — 5 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=968194796 ops=141729 p=3 *)
Lemma bsim_018_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA1RG_---0RE") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141745). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=968194798 ops=141729 p=3 *)
Lemma bsim_018_01 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA1RG_---1LB") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141745). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=968194796 ops=141729 p=3 *)
Lemma bsim_018_02 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA1RG_---1RE") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141745). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774726006 ops=141729 p=3 *)
Lemma bsim_018_03 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD0LG_0RA0RE_0LE---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141745). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774726006 ops=141729 p=3 *)
Lemma bsim_018_04 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB0LE_1RD0LG_0RA0RE_1LE---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141745). vm_cast_no_check (eq_refl (Some true)). Qed.
