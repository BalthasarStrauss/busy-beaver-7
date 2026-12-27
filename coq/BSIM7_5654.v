(* BSIM7_5654.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5654) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=151202498153921 ops=35698096 p=12 *)
Lemma bsim_5654_00 : halts (TM_from_str "1RB1LG_1LC0RF_1LD0LD_0LE---_1LA0RC_0RB0LE_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35698112). vm_cast_no_check (eq_refl (Some true)). Qed.
