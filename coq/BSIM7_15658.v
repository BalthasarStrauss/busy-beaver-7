(* BSIM7_15658.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15658) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18758020417995 ops=27081357 p=10 *)
Lemma bsim_15658_00 : halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LA_0LF1LG_1RA0LF_---0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27081373). vm_cast_no_check (eq_refl (Some true)). Qed.
