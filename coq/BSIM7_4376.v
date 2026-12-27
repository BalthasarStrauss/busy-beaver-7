(* BSIM7_4376.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=97627557411 ops=34926549 p=12 *)
Lemma bsim_4376_00 : ~ halts (TM_from_str "1RB0RC_0LC1RA_1RD1LB_1RE1LB_1LF0RB_---1LG_1LG0LE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 34926565). vm_cast_no_check (eq_refl (Some false)). Qed.
