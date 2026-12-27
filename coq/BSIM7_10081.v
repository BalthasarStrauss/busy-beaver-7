(* BSIM7_10081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28730077660671 ops=22739549 p=12 *)
Lemma bsim_10081_00 : halts (TM_from_str "1RB0LC_1LC0LG_1RD1LB_0RA0RE_0RA1RF_---1RC_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22739565). vm_cast_no_check (eq_refl (Some true)). Qed.
