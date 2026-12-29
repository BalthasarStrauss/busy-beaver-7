(* BSIM7_7627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055912135959417 ops=436982999 p=12 *)
Lemma bsim_7627_00 : halts (TM_from_str "1RB0LG_1LC1RF_0RD0LC_0LB1RE_1RF0RF_0RA0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 436983015). vm_cast_no_check (eq_refl (Some true)). Qed.
