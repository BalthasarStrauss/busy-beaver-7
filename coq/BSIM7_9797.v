(* BSIM7_9797.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=264236752891054 ops=42939419 p=6 *)
Lemma bsim_9797_00 : halts (TM_from_str "1RB1LF_1RC1LA_1RD0RA_1LE0RD_0LG0LF_1RD1LB_0LC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42939435). vm_cast_no_check (eq_refl (Some true)). Qed.
