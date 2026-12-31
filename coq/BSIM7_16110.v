(* BSIM7_16110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6685327084215 ops=20273548 p=12 *)
Lemma bsim_16110_00 : halts (TM_from_str "1RB0RF_1RC1RD_1LD1RA_0LA0LE_0LC1RC_0RB0RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20273564). vm_cast_no_check (eq_refl (Some true)). Qed.
