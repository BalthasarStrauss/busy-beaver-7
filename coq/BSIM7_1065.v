(* BSIM7_1065.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1065) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1125618648290634 ops=96984904 p=12 *)
Lemma bsim_1065_00 : halts (TM_from_str "1RB1LE_1RC0RF_1RD0LA_1LE0LB_1LF0LE_0LG0RC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96984920). vm_cast_no_check (eq_refl (Some true)). Qed.
