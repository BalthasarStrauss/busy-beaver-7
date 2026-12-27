(* BSIM7_10118.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64125246680279 ops=29425007 p=12 *)
Lemma bsim_10118_00 : halts (TM_from_str "1RB0LF_0RC1RB_1RD1LA_0RE1RA_1RF0RG_1LA0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29425023). vm_cast_no_check (eq_refl (Some true)). Qed.
