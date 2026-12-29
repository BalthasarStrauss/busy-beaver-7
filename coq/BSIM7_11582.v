(* BSIM7_11582.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11582) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21487105224787 ops=33125119 p=4 *)
Lemma bsim_11582_00 : halts (TM_from_str "1RB0RB_1LC0RA_1LB0LD_1LE1RB_0LF0LG_1LA1LF_0LD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 33125135). vm_cast_no_check (eq_refl (Some true)). Qed.
