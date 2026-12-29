(* BSIM7_12962.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5217329109268 ops=21713438 p=12 *)
Lemma bsim_12962_00 : halts (TM_from_str "1RB0RE_1LC0LG_1RD1LB_---0RE_1RG1RF_0RD0RA_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21713454). vm_cast_no_check (eq_refl (Some true)). Qed.
