(* BSIM7_11435.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11435) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=151405589921820 ops=47354780 p=12 *)
Lemma bsim_11435_00 : halts (TM_from_str "1RB---_1LC1RE_1RD0LC_1LB1RF_1RA0RD_1RG0RG_1RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47354796). vm_cast_no_check (eq_refl (Some true)). Qed.
