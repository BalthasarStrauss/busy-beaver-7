(* BSIM7_3503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63939957724904 ops=30739548 p=12 *)
Lemma bsim_3503_00 : halts (TM_from_str "1RB1LD_1RC1LE_0RD0RC_1LE0LG_0LF0LA_1LB0RD_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30739564). vm_cast_no_check (eq_refl (Some true)). Qed.
