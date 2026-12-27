(* BSIM7_3263.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5330441403679 ops=33256974 p=12 *)
Lemma bsim_3263_00 : halts (TM_from_str "1RB1LG_1LC0RD_1LA0LB_1RB0RE_1RF0RB_0RD1RD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33256990). vm_cast_no_check (eq_refl (Some true)). Qed.
