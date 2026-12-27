(* BSIM7_7554.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79448798887047 ops=24316483 p=12 *)
Lemma bsim_7554_00 : halts (TM_from_str "1RB1RF_1LC1RE_0RD0LC_0LB1LA_0RA0RF_1LG0RA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24316499). vm_cast_no_check (eq_refl (Some true)). Qed.
