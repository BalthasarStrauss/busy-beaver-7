(* BSIM7_071.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 71) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16116796755 ops=354356 p=12 *)
Lemma bsim_071_00 : halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD0RG_0RA1RF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 354372). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16116796779 ops=354356 p=12 *)
Lemma bsim_071_01 : halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD0RG_0RA1RF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 354372). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16116796757 ops=354356 p=12 *)
Lemma bsim_071_02 : halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD1RG_0RA1RF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 354372). vm_cast_no_check (eq_refl (Some true)). Qed.
