(* BSIM7_3571.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13193799010487 ops=34600205 p=12 *)
Lemma bsim_3571_00 : halts (TM_from_str "1RB1LD_1RC1RB_1LA0RB_0LC1LE_0LF1LD_1LG1LD_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34600221). vm_cast_no_check (eq_refl (Some true)). Qed.
