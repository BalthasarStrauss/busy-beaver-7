(* BSIM7_4113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22328709449453 ops=33146024 p=10 *)
Lemma bsim_4113_00 : halts (TM_from_str "1RB0RC_1RC1LA_1LD1RG_1RE0LD_0RF0RA_0LC0LG_0RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33146040). vm_cast_no_check (eq_refl (Some true)). Qed.
