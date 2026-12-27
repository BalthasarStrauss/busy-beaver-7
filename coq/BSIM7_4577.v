(* BSIM7_4577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=11432199783281 ops=28244116 p=6 *)
Lemma bsim_4577_00 : ~ halts (TM_from_str "1RB0RA_0LC0RG_0LB1LD_0LE0LB_0LF1RB_1RG0LG_0RA---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 28244132). vm_cast_no_check (eq_refl (Some false)). Qed.
