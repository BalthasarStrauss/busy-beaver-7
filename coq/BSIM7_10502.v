(* BSIM7_10502.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8818173014566 ops=44716658 p=6 *)
Lemma bsim_10502_00 : halts (TM_from_str "1RB---_0LC0RB_1RA1LD_1LA0LE_1LF0LB_1LB0LG_0LF1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44716674). vm_cast_no_check (eq_refl (Some true)). Qed.
