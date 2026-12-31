(* BSIM7_18495.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18495) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37557668747339 ops=22222151 p=8 *)
Lemma bsim_18495_00 : halts (TM_from_str "1RB---_1LC0RD_1RE0LD_1RC1LG_1RF0RC_0LD1RA_0LB1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22222167). vm_cast_no_check (eq_refl (Some true)). Qed.
