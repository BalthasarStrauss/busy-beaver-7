(* BSIM7_17343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8158732672739 ops=23464731 p=8 *)
Lemma bsim_17343_00 : halts (TM_from_str "1RB1LC_1LC1RG_1RF1LD_0LE1RA_0RC1LD_---0RA_1RE0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23464747). vm_cast_no_check (eq_refl (Some true)). Qed.
