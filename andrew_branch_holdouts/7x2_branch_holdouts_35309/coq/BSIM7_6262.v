(* BSIM7_6262.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6262) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=14923693951 ops=106354180 p=11 *)
Lemma bsim_6262_00 : ~ halts (TM_from_str "1RB1RG_1RC0RB_1LD0LF_1RB1LE_1LC0LD_0LG0RG_0LA---") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 106354196). vm_cast_no_check (eq_refl (Some false)). Qed.
