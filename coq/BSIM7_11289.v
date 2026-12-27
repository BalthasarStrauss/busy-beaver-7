(* BSIM7_11289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152766170081099 ops=46821721 p=8 *)
Lemma bsim_11289_00 : halts (TM_from_str "1RB1RC_0RC0RD_1LD0RF_0LE---_0LF0RC_1RA1RG_0LE0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
