(* BSIM7_16157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32840174793891 ops=20597681 p=10 *)
Lemma bsim_16157_00 : halts (TM_from_str "1RB0LF_1LC0RB_0LE0LD_0RA0LG_0RD0LB_1RD---_0RE0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20597697). vm_cast_no_check (eq_refl (Some true)). Qed.
