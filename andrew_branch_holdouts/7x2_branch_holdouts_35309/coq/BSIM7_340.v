(* BSIM7_340.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23571859185 ops=668694 p=12 *)
Lemma bsim_340_00 : halts (TM_from_str "1RB---_1LC1LE_1RE1LD_0LC0LD_0RF1RE_1LD1RG_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668710). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17679069581 ops=668694 p=12 *)
Lemma bsim_340_01 : halts (TM_from_str "1RB---_1LC1LE_1RE1LD_0LC0LD_0RF1RE_1LD1RG_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668710). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17679349869 ops=668694 p=12 *)
Lemma bsim_340_02 : halts (TM_from_str "1RB---_1LC1RE_1RE1LD_0LC0LD_0RF0LF_1LD1RG_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668710). vm_cast_no_check (eq_refl (Some true)). Qed.
