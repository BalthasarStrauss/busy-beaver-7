(* BSIM7_12706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49342988027664 ops=31259826 p=12 *)
Lemma bsim_12706_00 : halts (TM_from_str "1RB---_1LC0LF_1LE1RD_0RC0RD_1RE1LB_1LG1LC_1RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31259842). vm_cast_no_check (eq_refl (Some true)). Qed.
