(* BSIM7_17198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100878994397824 ops=24010497 p=12 *)
Lemma bsim_17198_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LA0LC_1RE1LC_0RF0RC_1RB0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24010513). vm_cast_no_check (eq_refl (Some true)). Qed.
