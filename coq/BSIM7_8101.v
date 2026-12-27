(* BSIM7_8101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76405565205125 ops=35486292 p=10 *)
Lemma bsim_8101_00 : halts (TM_from_str "1RB---_1RC1LF_0RD1RB_1RE0RB_1LC1RA_1LG0LF_1RC1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35486308). vm_cast_no_check (eq_refl (Some true)). Qed.
