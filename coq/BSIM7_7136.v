(* BSIM7_7136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62526194590 ops=26430554 p=12 *)
Lemma bsim_7136_00 : halts (TM_from_str "1RB1LF_0LC0RA_1LA1LD_1RE0LG_1RC1RD_0LC1LF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26430570). vm_cast_no_check (eq_refl (Some true)). Qed.
