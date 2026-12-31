(* BSIM7_16413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5217329109268 ops=21713438 p=12 *)
Lemma bsim_16413_00 : halts (TM_from_str "1RB0RD_1LC0LF_1RA1LB_1RF1RE_0RG0RA_1LB0RD_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21713454). vm_cast_no_check (eq_refl (Some true)). Qed.
