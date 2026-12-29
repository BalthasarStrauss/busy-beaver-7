(* BSIM7_11644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124058479517821 ops=45212145 p=8 *)
Lemma bsim_11644_00 : halts (TM_from_str "1RB0LB_1LC0RD_0LD0RA_1RA1RE_1LF1RG_---1LC_1LC1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45212161). vm_cast_no_check (eq_refl (Some true)). Qed.
