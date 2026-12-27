(* BSIM7_10801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55077523910 ops=45366351 p=9 *)
Lemma bsim_10801_00 : halts (TM_from_str "1RB1LC_0RC0RF_1RD0LE_1LC1RD_1LA1LE_1RG0RD_---1RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 45366367). vm_cast_no_check (eq_refl (Some true)). Qed.
