(* BSIM7_7841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13056346127265007 ops=491534375 p=12 *)
Lemma bsim_7841_00 : halts (TM_from_str "1RB1LG_1RC1LF_1RD0RC_1LE0LE_0LB0RB_1LE0LA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 491534391). vm_cast_no_check (eq_refl (Some true)). Qed.
