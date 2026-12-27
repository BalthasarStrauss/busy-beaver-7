(* BSIM7_2146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18439259264483 ops=30389689 p=12 *)
Lemma bsim_2146_00 : halts (TM_from_str "1RB0LF_1RC1RB_0RD1RG_1LE0LE_1LA1LD_---1RD_0RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30389705). vm_cast_no_check (eq_refl (Some true)). Qed.
