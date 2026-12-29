(* BSIM7_14753.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14753) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16454410061364 ops=20662380 p=10 *)
Lemma bsim_14753_00 : halts (TM_from_str "1RB1LE_1RC0LE_1RD0RF_0RE0RG_1LF0RB_0LA0LF_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20662396). vm_cast_no_check (eq_refl (Some true)). Qed.
