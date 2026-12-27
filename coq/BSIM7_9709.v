(* BSIM7_9709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=261978547722048 ops=38132187 p=12 *)
Lemma bsim_9709_00 : halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_1RA1LB_1RG0RD_---0LE_0RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38132203). vm_cast_no_check (eq_refl (Some true)). Qed.
