(* BSIM7_011.v — 5 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=968194794 ops=141728 p=3 *)
Lemma bsim_011_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA1LG_---1LG") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=968194796 ops=141728 p=3 *)
Lemma bsim_011_01 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA1LG_---1RG") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=968194795 ops=141728 p=3 *)
Lemma bsim_011_02 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA1RG_---0LF") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=968194796 ops=141728 p=3 *)
Lemma bsim_011_03 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA1RG_---0LG") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=968194794 ops=141728 p=3 *)
Lemma bsim_011_04 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA1RG_---0RG") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141744). vm_cast_no_check (eq_refl (Some true)). Qed.
