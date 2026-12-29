(* BSIM7_12905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103364373116494 ops=38363380 p=11 *)
Lemma bsim_12905_00 : halts (TM_from_str "1RB1RB_1LC1LF_1RD0LB_0RA1RE_1RC---_0LG1RF_0LC0RC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 38363396). vm_cast_no_check (eq_refl (Some true)). Qed.
