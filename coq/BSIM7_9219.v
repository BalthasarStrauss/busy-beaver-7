(* BSIM7_9219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10038461997623 ops=41429523 p=8 *)
Lemma bsim_9219_00 : halts (TM_from_str "1RB---_1RC1RB_0RD0RA_1RE1LA_1LF0RB_0LG0LF_1LD0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41429539). vm_cast_no_check (eq_refl (Some true)). Qed.
