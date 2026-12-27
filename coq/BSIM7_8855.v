(* BSIM7_8855.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106484206268 ops=40824850 p=8 *)
Lemma bsim_8855_00 : halts (TM_from_str "1RB1LD_1LB1RC_1RD0RB_1LE1LG_0LF0RA_1RB1LA_---0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40824866). vm_cast_no_check (eq_refl (Some true)). Qed.
