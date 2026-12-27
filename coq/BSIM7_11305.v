(* BSIM7_11305.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11305) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165496700679295 ops=46821721 p=8 *)
Lemma bsim_11305_00 : halts (TM_from_str "1RB1RC_0RC1LG_1LD0RF_1RE---_0LF0LF_1RA0RG_1LE0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
