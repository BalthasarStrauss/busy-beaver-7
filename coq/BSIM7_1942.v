(* BSIM7_1942.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1942) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84945530430 ops=28051834 p=12 *)
Lemma bsim_1942_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_1LE1LC_1LC1LA_0RG0RC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28051850). vm_cast_no_check (eq_refl (Some true)). Qed.
