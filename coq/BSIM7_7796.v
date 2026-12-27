(* BSIM7_7796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63939954460464 ops=30739548 p=12 *)
Lemma bsim_7796_00 : halts (TM_from_str "1RB1LD_1RC---_0RD0RC_1LE1LB_0LF0LA_1LG0RD_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30739564). vm_cast_no_check (eq_refl (Some true)). Qed.
