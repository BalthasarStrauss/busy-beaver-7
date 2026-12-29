(* BSIM7_7840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13056345866493483 ops=491534375 p=12 *)
Lemma bsim_7840_00 : halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1LE1RC_1RF0LA_0LB1LF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 491534391). vm_cast_no_check (eq_refl (Some true)). Qed.
