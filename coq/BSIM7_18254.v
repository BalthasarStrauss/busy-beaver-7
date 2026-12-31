(* BSIM7_18254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30209268392579 ops=22324772 p=8 *)
Lemma bsim_18254_00 : halts (TM_from_str "1RB0RA_1LC0RF_1RG0RD_1RA0LE_1LF0RD_1LC1LE_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22324788). vm_cast_no_check (eq_refl (Some true)). Qed.
