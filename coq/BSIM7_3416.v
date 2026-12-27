(* BSIM7_3416.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106442263144 ops=39059696 p=12 *)
Lemma bsim_3416_00 : halts (TM_from_str "1RB0LF_0RC1RC_0LD0RB_1RE1RA_1LA---_0LD1LG_0LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39059712). vm_cast_no_check (eq_refl (Some true)). Qed.
