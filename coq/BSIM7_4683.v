(* BSIM7_4683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105868676664814 ops=27509992 p=12 *)
Lemma bsim_4683_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LC1LD_0LE1LA_1LB0LF_1LE1LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27510008). vm_cast_no_check (eq_refl (Some true)). Qed.
