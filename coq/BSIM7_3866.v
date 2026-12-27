(* BSIM7_3866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14264748625413 ops=32278670 p=8 *)
Lemma bsim_3866_00 : halts (TM_from_str "1RB0LA_1RC1RF_1LD1RG_---1LE_1LA0RD_1RA0RB_0RE0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32278686). vm_cast_no_check (eq_refl (Some true)). Qed.
