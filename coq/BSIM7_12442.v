(* BSIM7_12442.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31175331412127 ops=22094481 p=12 *)
Lemma bsim_12442_00 : halts (TM_from_str "1RB0RA_1LC1LG_1RC1LD_0LB0LE_0RF1LB_1RA---_1RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22094497). vm_cast_no_check (eq_refl (Some true)). Qed.
