(* BSIM7_17716.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17716) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129271521004665 ops=21747963 p=12 *)
Lemma bsim_17716_00 : halts (TM_from_str "1RB1RG_1LC1LE_0RD1LB_0RA1RC_1RF0LE_0RD1RD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21747979). vm_cast_no_check (eq_refl (Some true)). Qed.
