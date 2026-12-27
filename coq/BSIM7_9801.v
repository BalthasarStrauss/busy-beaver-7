(* BSIM7_9801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=232546320933571 ops=42984609 p=12 *)
Lemma bsim_9801_00 : halts (TM_from_str "1RB0LF_1RC1RG_0RD0RA_1LE1RA_0LA0LE_---1RD_1LF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42984625). vm_cast_no_check (eq_refl (Some true)). Qed.
