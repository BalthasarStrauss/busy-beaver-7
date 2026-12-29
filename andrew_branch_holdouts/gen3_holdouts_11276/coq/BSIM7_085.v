(* BSIM7_085.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 85) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=30066804867 ops=326013 p=12 *)
Lemma bsim_085_00 : ~ halts (TM_from_str "1RB0LF_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LA0RA_---0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 326029). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=10760016545 ops=451641 p=12 *)
Lemma bsim_085_01 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE0LG_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760016546 ops=451641 p=12 *)
Lemma bsim_085_02 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE0LG_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.
