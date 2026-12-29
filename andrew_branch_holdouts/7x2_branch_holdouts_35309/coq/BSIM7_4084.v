(* BSIM7_4084.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4084) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127878295561513 ops=43318436 p=12 *)
Lemma bsim_4084_00 : halts (TM_from_str "1RB0RG_1RC0LF_1LD0RA_1RE0LD_0RF---_0LC1LB_1LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43318452). vm_cast_no_check (eq_refl (Some true)). Qed.
