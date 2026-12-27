(* BSIM7_2168.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99444209687606 ops=30682374 p=12 *)
Lemma bsim_2168_00 : halts (TM_from_str "1RB1LD_1LC1LE_0LB1RA_1RE0LD_0RC1RF_---0RG_1LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
