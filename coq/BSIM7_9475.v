(* BSIM7_9475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51242665287585 ops=42564564 p=12 *)
Lemma bsim_9475_00 : halts (TM_from_str "1RB0LG_1RC1RC_1RD0RB_1LE1LF_---1RF_1RD1LA_1LF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42564580). vm_cast_no_check (eq_refl (Some true)). Qed.
