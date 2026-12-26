(* BSIM7_1639.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1639) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=81389618945 ops=21913667 p=12 *)
Lemma bsim_1639_00 : ~ halts (TM_from_str "1RB0RB_1LC1LF_1RF0LD_1LE1RC_0LB1LG_0LB0RA_0LE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 21913683). vm_cast_no_check (eq_refl (Some false)). Qed.
