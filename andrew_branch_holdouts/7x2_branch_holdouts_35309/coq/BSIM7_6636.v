(* BSIM7_6636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31355871565 ops=153303139 p=6 *)
Lemma bsim_6636_00 : halts (TM_from_str "1RB1LF_1RC0LE_0RD0RG_1RE0RG_1LB1RF_0RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 153303155). vm_cast_no_check (eq_refl (Some true)). Qed.
