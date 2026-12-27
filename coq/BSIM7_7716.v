(* BSIM7_7716.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7716) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83904544626863 ops=28741068 p=12 *)
Lemma bsim_7716_00 : halts (TM_from_str "1RB0RE_0LC1RA_0LD1LC_1LA0LF_---0RA_0LD1LG_0RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28741084). vm_cast_no_check (eq_refl (Some true)). Qed.
