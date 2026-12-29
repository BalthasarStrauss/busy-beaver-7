(* BSIM7_4148.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84238729713069 ops=45589185 p=12 *)
Lemma bsim_4148_00 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1RC_1LF0LA_0LB1LF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45589201). vm_cast_no_check (eq_refl (Some true)). Qed.
