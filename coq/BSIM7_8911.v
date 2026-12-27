(* BSIM7_8911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111568152451 ops=41015151 p=12 *)
Lemma bsim_8911_00 : halts (TM_from_str "1RB0RD_1RC1LB_0RD0RA_1LE0LB_1LD0RF_---1LG_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41015167). vm_cast_no_check (eq_refl (Some true)). Qed.
