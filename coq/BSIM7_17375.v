(* BSIM7_17375.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64415844592205 ops=24372280 p=12 *)
Lemma bsim_17375_00 : halts (TM_from_str "1RB0LB_1RC0RB_1LD0LE_1LA0LC_1LF0RD_0LB0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24372296). vm_cast_no_check (eq_refl (Some true)). Qed.
