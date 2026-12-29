(* BSIM7_12592.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12592) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73527091374433 ops=40793990 p=12 *)
Lemma bsim_12592_00 : halts (TM_from_str "1RB0RD_1RC1RB_1LD0RB_1LF1LE_0LD1LA_0LG0LC_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40794006). vm_cast_no_check (eq_refl (Some true)). Qed.
