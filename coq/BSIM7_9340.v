(* BSIM7_9340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172826326478774 ops=41911689 p=10 *)
Lemma bsim_9340_00 : halts (TM_from_str "1RB1LD_1LC0RG_0RE1RD_1RA0RB_1RC1LF_1LE0LF_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41911705). vm_cast_no_check (eq_refl (Some true)). Qed.
