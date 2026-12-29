(* BSIM7_15371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10361103130700 ops=26467876 p=12 *)
Lemma bsim_15371_00 : halts (TM_from_str "1RB---_0RC1RA_1LD1RE_1RC0LG_0RF1RB_1RD0RG_0RC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26467892). vm_cast_no_check (eq_refl (Some true)). Qed.
