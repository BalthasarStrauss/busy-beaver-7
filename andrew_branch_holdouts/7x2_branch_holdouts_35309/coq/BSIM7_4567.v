(* BSIM7_4567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59734367793 ops=54137404 p=12 *)
Lemma bsim_4567_00 : halts (TM_from_str "1RB---_0LC1LG_0RF0RD_1LE1RD_1LB0LF_1RC1LF_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54137420). vm_cast_no_check (eq_refl (Some true)). Qed.
