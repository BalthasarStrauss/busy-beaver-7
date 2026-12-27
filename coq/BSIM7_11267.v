(* BSIM7_11267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25754564067740 ops=46785481 p=7 *)
Lemma bsim_11267_00 : halts (TM_from_str "1RB---_1LC1RE_0LD0LB_1LA0LC_0RE0RF_1LG0LA_0LG0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 46785497). vm_cast_no_check (eq_refl (Some true)). Qed.
