(* BSIM7_15376.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22162021996583 ops=20470797 p=12 *)
Lemma bsim_15376_00 : halts (TM_from_str "1RB0RB_0RC0LE_1RD0LA_1RE1RA_1LF1RG_1LA0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20470813). vm_cast_no_check (eq_refl (Some true)). Qed.
