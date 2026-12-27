(* BSIM7_5506.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66523026493134 ops=35256519 p=10 *)
Lemma bsim_5506_00 : halts (TM_from_str "1RB0LG_1RC0RB_1LD0LF_1RC0LE_1LD0LE_0RA1RG_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35256535). vm_cast_no_check (eq_refl (Some true)). Qed.
