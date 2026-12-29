(* BSIM7_3495.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3495) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74583188646100 ops=30682374 p=12 *)
Lemma bsim_3495_00 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC1RG_1RA1RD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
