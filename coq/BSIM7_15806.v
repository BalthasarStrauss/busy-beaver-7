(* BSIM7_15806.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28722325596409 ops=26056799 p=6 *)
Lemma bsim_15806_00 : halts (TM_from_str "1RB1RD_1LC0LB_1RD1LB_---1RE_0RA1RF_0RG0RF_1LC1LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26056815). vm_cast_no_check (eq_refl (Some true)). Qed.
