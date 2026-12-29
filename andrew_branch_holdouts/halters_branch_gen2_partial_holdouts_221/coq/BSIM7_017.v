(* BSIM7_017.v — 5 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=968283692 ops=141729 p=3 *)
Lemma bsim_017_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0LB1RG_---0RE") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141745). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=968283694 ops=141729 p=3 *)
Lemma bsim_017_01 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0LB1RG_---1LB") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141745). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=968283692 ops=141729 p=3 *)
Lemma bsim_017_02 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0LB1RG_---1RE") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141745). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=968194796 ops=141729 p=3 *)
Lemma bsim_017_03 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA0RG_---0RE") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141745). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=968194796 ops=141729 p=3 *)
Lemma bsim_017_04 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA0RG_---1RE") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141745). vm_cast_no_check (eq_refl (Some true)). Qed.
