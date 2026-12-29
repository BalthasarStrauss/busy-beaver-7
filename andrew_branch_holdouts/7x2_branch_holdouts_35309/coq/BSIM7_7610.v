(* BSIM7_7610.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110818677377 ops=403284912 p=6 *)
Lemma bsim_7610_00 : halts (TM_from_str "1RB0RG_1RC0LE_0RD0RG_1RE0RG_1LB1RF_0RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 403284928). vm_cast_no_check (eq_refl (Some true)). Qed.
