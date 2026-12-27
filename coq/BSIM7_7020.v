(* BSIM7_7020.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7020) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54282397555566 ops=31866947 p=12 *)
Lemma bsim_7020_00 : halts (TM_from_str "1RB1RG_1LC1RF_1RD1LB_0RA1RE_1RD0RD_1RA0LC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31866963). vm_cast_no_check (eq_refl (Some true)). Qed.
