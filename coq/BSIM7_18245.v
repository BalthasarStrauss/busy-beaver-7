(* BSIM7_18245.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39209583598 ops=22293003 p=12 *)
Lemma bsim_18245_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RF_0LE1LD_1RB1LB_0RG0LE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22293019). vm_cast_no_check (eq_refl (Some true)). Qed.
