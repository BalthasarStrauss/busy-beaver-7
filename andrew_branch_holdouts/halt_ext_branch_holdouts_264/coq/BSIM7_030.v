(* BSIM7_030.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 30) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=2146557159 ops=23329378 p=12 *)
Lemma bsim_030_00 : ~ halts (TM_from_str "1RB0LE_1LC1LB_1LF1LD_1RE0LG_0RG0LF_---0LD_1RG0RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 23329394). vm_cast_no_check (eq_refl (Some false)). Qed.
