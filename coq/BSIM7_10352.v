(* BSIM7_10352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158263358622255 ops=44106695 p=12 *)
Lemma bsim_10352_00 : halts (TM_from_str "1RB1RC_1LA0RD_0RG0RB_1LE1RF_1LF0LF_1RA1LE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44106711). vm_cast_no_check (eq_refl (Some true)). Qed.
