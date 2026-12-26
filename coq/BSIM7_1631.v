(* BSIM7_1631.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1631) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12116550202178 ops=20963255 p=12 *)
Lemma bsim_1631_00 : halts (TM_from_str "1RB0RC_1RC1RG_0RD0LG_1LE1RG_0LF0RA_---1LC_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20963271). vm_cast_no_check (eq_refl (Some true)). Qed.
