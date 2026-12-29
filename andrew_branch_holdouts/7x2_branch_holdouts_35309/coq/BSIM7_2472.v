(* BSIM7_2472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15302131478737 ops=17040086 p=12 *)
Lemma bsim_2472_00 : halts (TM_from_str "1RB0LG_0RC0LE_1RD1RB_1RE---_1LF1LE_0RA0LE_1RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17040102). vm_cast_no_check (eq_refl (Some true)). Qed.
