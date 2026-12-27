(* BSIM7_11301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=254610155622399 ops=46821721 p=8 *)
Lemma bsim_11301_00 : halts (TM_from_str "1RB1RC_0RC1LG_0LD0RF_1RE---_0LF0RC_1RA0RG_1LA0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
