(* BSIM7_10920.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10920) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83269700109152 ops=46089445 p=12 *)
Lemma bsim_10920_00 : halts (TM_from_str "1RB0RG_1RC0RF_0RD1RB_0LE0RA_1LF1LE_1RC0LE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46089461). vm_cast_no_check (eq_refl (Some true)). Qed.
