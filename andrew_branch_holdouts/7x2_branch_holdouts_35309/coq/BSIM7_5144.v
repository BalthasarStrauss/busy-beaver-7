(* BSIM7_5144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=190668609509 ops=80766375 p=6 *)
Lemma bsim_5144_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA0RG_1RA1RD_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 80766391). vm_cast_no_check (eq_refl (Some true)). Qed.
