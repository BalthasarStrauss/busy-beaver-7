(* BSIM7_13771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114888542003880 ops=21646833 p=12 *)
Lemma bsim_13771_00 : halts (TM_from_str "1RB---_1RC1LE_1RD0RF_1LB0LG_0LD0LB_0RC0RE_0LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21646849). vm_cast_no_check (eq_refl (Some true)). Qed.
