(* BSIM7_13927.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13927) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41529029261 ops=23033273 p=12 *)
Lemma bsim_13927_00 : halts (TM_from_str "1RB1LG_0RC0LF_0LD1RG_1LE1RB_0RF0LB_---1RA_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23033289). vm_cast_no_check (eq_refl (Some true)). Qed.
