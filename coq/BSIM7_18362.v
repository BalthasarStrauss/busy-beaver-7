(* BSIM7_18362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89800429096860 ops=22902944 p=7 *)
Lemma bsim_18362_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA0RC_0LD1LE_1RF1RG_0RB0RA_---1LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22902960). vm_cast_no_check (eq_refl (Some true)). Qed.
