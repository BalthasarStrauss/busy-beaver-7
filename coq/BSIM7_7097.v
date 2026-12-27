(* BSIM7_7097.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7097) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23208854853039 ops=21620886 p=12 *)
Lemma bsim_7097_00 : halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LB_0LF1LD_1LG0LA_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21620902). vm_cast_no_check (eq_refl (Some true)). Qed.
