(* BSIM7_9153.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63724624376982 ops=30796336 p=12 *)
Lemma bsim_9153_00 : halts (TM_from_str "1RB0LF_1RC---_0RD0LD_1LE0RG_0LA0LE_0RF1RD_0LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30796352). vm_cast_no_check (eq_refl (Some true)). Qed.
