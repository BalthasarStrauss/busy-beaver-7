(* BSIM7_14090.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14090) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88743907461806 ops=23606620 p=12 *)
Lemma bsim_14090_00 : halts (TM_from_str "1RB0LF_0RC1RB_0RD0LC_1RE0RG_1LF0RF_1LA0LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23606636). vm_cast_no_check (eq_refl (Some true)). Qed.
