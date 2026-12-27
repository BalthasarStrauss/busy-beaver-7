(* BSIM7_10510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69992137797378 ops=44783496 p=12 *)
Lemma bsim_10510_00 : halts (TM_from_str "1RB1LF_1RC1RF_0RD0RE_1LE---_1LB0LG_0LE1LG_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44783512). vm_cast_no_check (eq_refl (Some true)). Qed.
