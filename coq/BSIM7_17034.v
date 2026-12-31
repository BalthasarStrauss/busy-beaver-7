(* BSIM7_17034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468582428287 ops=23570710 p=12 *)
Lemma bsim_17034_00 : halts (TM_from_str "1RB0LA_1RC---_0RD0LE_1LE0RF_1LC0LE_0LG0RA_1RG1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23570726). vm_cast_no_check (eq_refl (Some true)). Qed.
