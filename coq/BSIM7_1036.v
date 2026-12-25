(* BSIM7_1036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=433681877543 ops=82247399 p=12 *)
Lemma bsim_1036_00 : halts (TM_from_str "1RB1RF_1LC0RG_1RA1LD_0LE1LG_0RB1LB_---1RE_0LC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 82247415). vm_cast_no_check (eq_refl (Some true)). Qed.
