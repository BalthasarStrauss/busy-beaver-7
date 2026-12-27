(* BSIM7_3710.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=48570384139918 ops=26517451 p=12 *)
Lemma bsim_3710_00 : ~ halts (TM_from_str "1RB0RG_0LC0LB_1RD1LB_1RD1RE_0RF0RB_1RA0RE_1LB---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 26517467). vm_cast_no_check (eq_refl (Some false)). Qed.
