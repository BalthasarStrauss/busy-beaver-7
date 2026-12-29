(* BSIM7_13461.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13461) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45225449426078 ops=42036332 p=12 *)
Lemma bsim_13461_00 : halts (TM_from_str "1RB0RB_1RC1LE_1LD0LC_1RB1LB_1RA1RF_---0RG_0RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42036348). vm_cast_no_check (eq_refl (Some true)). Qed.
