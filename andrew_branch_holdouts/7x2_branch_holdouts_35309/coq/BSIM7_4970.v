(* BSIM7_4970.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4970) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130913401550 ops=70414824 p=12 *)
Lemma bsim_4970_00 : halts (TM_from_str "1RB1RD_1RC1LG_0RD0RB_1LE0RA_1LF---_0RB0LC_0LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70414840). vm_cast_no_check (eq_refl (Some true)). Qed.
