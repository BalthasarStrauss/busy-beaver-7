(* BSIM7_12501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528675967222 ops=29471573 p=12 *)
Lemma bsim_12501_00 : halts (TM_from_str "1RB1LD_0LC0RB_0RG0RD_1LE---_0LF0LD_1LG0RD_1RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
