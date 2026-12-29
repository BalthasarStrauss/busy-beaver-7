(* BSIM7_5083.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5083) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=254504545991630 ops=71540969 p=12 *)
Lemma bsim_5083_00 : halts (TM_from_str "1RB---_0RC1RA_1RD1RB_0RE0LE_1LF1RC_1LG0LF_0LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71540985). vm_cast_no_check (eq_refl (Some true)). Qed.
