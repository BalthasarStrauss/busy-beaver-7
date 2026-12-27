(* BSIM7_4195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78768806630 ops=25404145 p=12 *)
Lemma bsim_4195_00 : halts (TM_from_str "1RB0RE_0LC0RG_1LD1LC_1RA1LB_1RF1RD_---1LA_0LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25404161). vm_cast_no_check (eq_refl (Some true)). Qed.
