(* BSIM7_11779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31456865082662 ops=22561012 p=10 *)
Lemma bsim_11779_00 : halts (TM_from_str "1RB0LA_0LC1LE_1LD1LB_0RB---_1LA1RF_0LA0RG_0RB0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22561028). vm_cast_no_check (eq_refl (Some true)). Qed.
