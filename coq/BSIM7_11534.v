(* BSIM7_11534.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11534) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65422579639 ops=27076751 p=12 *)
Lemma bsim_11534_00 : halts (TM_from_str "1RB0RC_1LC1RA_0LD1LC_1LE1LA_0RF0RG_---1RE_0RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27076767). vm_cast_no_check (eq_refl (Some true)). Qed.
