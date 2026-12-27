(* BSIM7_11307.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157009695210835 ops=46821721 p=8 *)
Lemma bsim_11307_00 : halts (TM_from_str "1RB1RD_0LC0LF_0RD1RC_1LE0RG_0LF---_0LG0RD_1RA0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
