(* BSIM7_2244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7257865293136 ops=11783505 p=12 *)
Lemma bsim_2244_00 : halts (TM_from_str "1RB1RG_1RC0LE_1RD1LF_1RE0RC_1LB1LE_---1RA_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11783521). vm_cast_no_check (eq_refl (Some true)). Qed.
