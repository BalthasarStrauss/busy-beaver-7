(* BSIM7_7794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63853176262734 ops=30718664 p=12 *)
Lemma bsim_7794_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LG1LD_0LE---_1LF0RC_1RB0LG_0RC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718680). vm_cast_no_check (eq_refl (Some true)). Qed.
