(* BSIM7_15274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66520568828979 ops=26357873 p=12 *)
Lemma bsim_15274_00 : halts (TM_from_str "1RB0RF_1RC0RA_1LD1LB_1LE0LE_1RB0LD_1RD1RG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26357889). vm_cast_no_check (eq_refl (Some true)). Qed.
