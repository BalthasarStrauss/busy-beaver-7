(* BSIM7_9571.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36219087731982 ops=20511368 p=12 *)
Lemma bsim_9571_00 : halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LE1RD_1LF0LB_0LG0LD_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20511384). vm_cast_no_check (eq_refl (Some true)). Qed.
