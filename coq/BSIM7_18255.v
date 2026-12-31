(* BSIM7_18255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43980607717396 ops=22325886 p=12 *)
Lemma bsim_18255_00 : halts (TM_from_str "1RB---_0RC1RC_1RD0RA_1RE0LD_1LF1RF_0RC0LG_1RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22325902). vm_cast_no_check (eq_refl (Some true)). Qed.
