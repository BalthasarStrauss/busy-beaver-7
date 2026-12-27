(* BSIM7_11297.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157009708604387 ops=46821721 p=8 *)
Lemma bsim_11297_00 : halts (TM_from_str "1RB1RC_0RC1LF_0LD0RG_0RE---_1LF0LG_1LE0LE_1RA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
