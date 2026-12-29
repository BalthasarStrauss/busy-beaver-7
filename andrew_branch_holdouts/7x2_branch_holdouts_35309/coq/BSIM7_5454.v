(* BSIM7_5454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140684645 ops=87855389 p=10 *)
Lemma bsim_5454_00 : halts (TM_from_str "1RB1RA_1LC1RB_0LG0LD_1LA1RE_1RF1LE_0RF0RB_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855405). vm_cast_no_check (eq_refl (Some true)). Qed.
