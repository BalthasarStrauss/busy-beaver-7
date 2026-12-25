(* BSIM7_1106.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1106) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53211479677349 ops=21432204 p=12 *)
Lemma bsim_1106_00 : halts (TM_from_str "1RB0RD_1RC1RA_1LA1RG_0LE1LD_0RF0LD_1LB---_0RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21432220). vm_cast_no_check (eq_refl (Some true)). Qed.
