(* BSIM7_668.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63888896350386 ops=20122919 p=12 *)
Lemma bsim_668_00 : halts (TM_from_str "1RB0RG_0RC1RG_1LD1RF_0RE0LD_1LC1RE_1RB1LA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20122935). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68063445502229 ops=20126570 p=12 *)
Lemma bsim_668_01 : halts (TM_from_str "1RB0RE_1LC0RC_0LD0LC_1RE0RG_1RF1RD_0RA0LB_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20126586). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30923890364218 ops=20213886 p=12 *)
Lemma bsim_668_02 : halts (TM_from_str "1RB0RE_1LC1RA_1LE0LD_1LC1LF_1RA0LC_1LG0LE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20213902). vm_cast_no_check (eq_refl (Some true)). Qed.
