(* BSIM7_10153.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90287779406261 ops=33464059 p=12 *)
Lemma bsim_10153_00 : halts (TM_from_str "1RB0RB_0LC0RC_1RE0LD_0RE0LG_0RF---_1LG1RA_1LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33464075). vm_cast_no_check (eq_refl (Some true)). Qed.
