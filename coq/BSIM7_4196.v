(* BSIM7_4196.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4196) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15185052689588 ops=25477012 p=12 *)
Lemma bsim_4196_00 : halts (TM_from_str "1RB1RA_1LC0RA_---0LD_0LE1LF_1RA0LA_1LG0LB_1RF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25477028). vm_cast_no_check (eq_refl (Some true)). Qed.
