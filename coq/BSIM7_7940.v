(* BSIM7_7940.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=194761526674 ops=34388913 p=12 *)
Lemma bsim_7940_00 : halts (TM_from_str "1RB1RA_0LC0RC_0LD1LC_1LA0LE_1RE0RF_1RB0RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34388929). vm_cast_no_check (eq_refl (Some true)). Qed.
