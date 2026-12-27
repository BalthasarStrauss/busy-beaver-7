(* BSIM7_10829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=210310805918195 ops=45520360 p=12 *)
Lemma bsim_10829_00 : halts (TM_from_str "1RB1RF_1RC1RE_1LD0LC_1RB1LC_0RA0RG_---0RA_0LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45520376). vm_cast_no_check (eq_refl (Some true)). Qed.
