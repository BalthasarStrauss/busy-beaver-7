(* BSIM7_2366.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122661334749607 ops=32865319 p=12 *)
Lemma bsim_2366_00 : halts (TM_from_str "1RB---_1RC0RB_1LD0RB_1RF1LE_1RE1LF_1LA0LG_0LC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32865335). vm_cast_no_check (eq_refl (Some true)). Qed.
