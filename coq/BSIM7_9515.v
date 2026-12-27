(* BSIM7_9515.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9515) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=162503310321711 ops=42613184 p=12 *)
Lemma bsim_9515_00 : halts (TM_from_str "1RB0RC_1LC0LB_1RD0LB_1RF0RE_1RA1RG_0RB1RF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42613200). vm_cast_no_check (eq_refl (Some true)). Qed.
