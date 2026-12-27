(* BSIM7_7077.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7077) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19414505977140 ops=38280211 p=12 *)
Lemma bsim_7077_00 : halts (TM_from_str "1RB0LB_0LC1RF_1RE0LD_1RA1LC_---1RA_1LD1RG_1LE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38280227). vm_cast_no_check (eq_refl (Some true)). Qed.
