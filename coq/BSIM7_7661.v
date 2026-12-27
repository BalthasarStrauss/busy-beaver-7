(* BSIM7_7661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656108752876 ops=27160514 p=12 *)
Lemma bsim_7661_00 : halts (TM_from_str "1RB0LF_1RC---_0RD1LA_1RE0LF_1RF0RE_1LG0RG_0LC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27160530). vm_cast_no_check (eq_refl (Some true)). Qed.
