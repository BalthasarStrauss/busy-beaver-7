(* BSIM7_13644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19989675385587 ops=20989824 p=12 *)
Lemma bsim_13644_00 : halts (TM_from_str "1RB1RA_1LC0RE_0RD0LC_1LB1RD_0RD1RF_0RA1RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20989840). vm_cast_no_check (eq_refl (Some true)). Qed.
