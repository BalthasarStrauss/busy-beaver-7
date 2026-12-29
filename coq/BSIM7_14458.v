(* BSIM7_14458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48756620217425 ops=24003537 p=12 *)
Lemma bsim_14458_00 : halts (TM_from_str "1RB0RD_1LC0RE_0RD0LC_1LB1RD_1RF1RA_1RC0RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24003553). vm_cast_no_check (eq_refl (Some true)). Qed.
