(* BSIM7_7897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107752369512918 ops=33550424 p=10 *)
Lemma bsim_7897_00 : halts (TM_from_str "1RB0LD_1RC1RG_1LA0RB_1LE1RB_---0LF_1LE0LG_1RB1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33550440). vm_cast_no_check (eq_refl (Some true)). Qed.
