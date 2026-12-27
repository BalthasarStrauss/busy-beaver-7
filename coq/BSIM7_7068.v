(* BSIM7_7068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52284164565504 ops=37320587 p=12 *)
Lemma bsim_7068_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_1RF0LF_0RC0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37320603). vm_cast_no_check (eq_refl (Some true)). Qed.
