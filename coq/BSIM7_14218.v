(* BSIM7_14218.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96104958315361 ops=24729182 p=12 *)
Lemma bsim_14218_00 : halts (TM_from_str "1RB1RF_1RC1LE_1RD1RG_1RE0RA_1RF0LE_1LB0RB_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24729198). vm_cast_no_check (eq_refl (Some true)). Qed.
