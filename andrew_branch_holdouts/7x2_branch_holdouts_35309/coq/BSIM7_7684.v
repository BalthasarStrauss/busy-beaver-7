(* BSIM7_7684.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11692799069648278 ops=464766702 p=12 *)
Lemma bsim_7684_00 : halts (TM_from_str "1RB---_1RC0RA_0RD0RB_1RE0LB_1LF1RC_0LG0LF_1RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 464766718). vm_cast_no_check (eq_refl (Some true)). Qed.
