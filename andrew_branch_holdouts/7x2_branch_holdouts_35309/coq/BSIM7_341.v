(* BSIM7_341.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23571859183 ops=668694 p=12 *)
Lemma bsim_341_00 : halts (TM_from_str "1RB---_1LC1RE_1RE1LD_0LC0LD_0RF1RE_1LD1RG_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668710). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17679069579 ops=668694 p=12 *)
Lemma bsim_341_01 : halts (TM_from_str "1RB---_1LC1RE_1RE1LD_0LC0LD_0RF1RE_1LD1RG_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668710). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17679349903 ops=668699 p=12 *)
Lemma bsim_341_02 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1LE1RC_0LB0RB_1LE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668715). vm_cast_no_check (eq_refl (Some true)). Qed.
