(* BSIM7_6242.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6242) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21549710373285 ops=37983300 p=6 *)
Lemma bsim_6242_00 : halts (TM_from_str "1RB1LD_1RC1LA_0LD1RF_1RE0LA_---1RB_1LE1RG_1LA0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37983316). vm_cast_no_check (eq_refl (Some true)). Qed.
