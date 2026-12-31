(* BSIM7_18461.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18461) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113788352024615 ops=23356375 p=12 *)
Lemma bsim_18461_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE---_1LB1RA_1RD0RG_0LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23356391). vm_cast_no_check (eq_refl (Some true)). Qed.
