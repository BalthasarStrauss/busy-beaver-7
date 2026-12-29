(* BSIM7_7307.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6090069432049532 ops=277260745 p=12 *)
Lemma bsim_7307_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RF_1RD0LG_1LB1RA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 277260761). vm_cast_no_check (eq_refl (Some true)). Qed.
