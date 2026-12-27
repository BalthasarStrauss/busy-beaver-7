(* BSIM7_9468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=622097745579006 ops=42555506 p=12 *)
Lemma bsim_9468_00 : halts (TM_from_str "1RB0RB_1RC1RB_1LD1RD_1RF1LE_1RD0LE_1LA1RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42555522). vm_cast_no_check (eq_refl (Some true)). Qed.
