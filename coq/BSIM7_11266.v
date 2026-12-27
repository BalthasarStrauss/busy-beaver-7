(* BSIM7_11266.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1527026186498 ops=46784934 p=8 *)
Lemma bsim_11266_00 : halts (TM_from_str "1RB1LA_0RC1LG_1RD0LA_1RE0RB_1RF0RG_0LA---_0LA0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46784950). vm_cast_no_check (eq_refl (Some true)). Qed.
