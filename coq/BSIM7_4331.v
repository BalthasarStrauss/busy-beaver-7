(* BSIM7_4331.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145606137571 ops=28609530 p=12 *)
Lemma bsim_4331_00 : halts (TM_from_str "1RB0RE_1LC1LF_1LA0RD_1RC0RD_1LD0LB_0LG0LE_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28609546). vm_cast_no_check (eq_refl (Some true)). Qed.
