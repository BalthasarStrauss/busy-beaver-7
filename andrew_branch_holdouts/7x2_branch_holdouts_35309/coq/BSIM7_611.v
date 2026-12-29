(* BSIM7_611.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184688496189 ops=1486251 p=12 *)
Lemma bsim_611_00 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_0LC1RB_1RF0LE_0RD1RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184688496191 ops=1486251 p=12 *)
Lemma bsim_611_01 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_0LC1RB_1RF0LE_0RD1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184688496187 ops=1486251 p=12 *)
Lemma bsim_611_02 : halts (TM_from_str "1RB1RF_1RC1LE_1LD0RA_0LC1RB_---0LF_1RG0LF_0RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.
