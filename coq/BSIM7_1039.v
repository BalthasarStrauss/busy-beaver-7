(* BSIM7_1039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222383839623 ops=85054877 p=12 *)
Lemma bsim_1039_00 : halts (TM_from_str "1RB0RC_1LA0RF_1LD1RC_1RG0LE_1RA1LE_0LC1RD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 85054893). vm_cast_no_check (eq_refl (Some true)). Qed.
