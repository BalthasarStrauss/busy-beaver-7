(* BSIM7_3152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=330197781889711 ops=37839018 p=12 *)
Lemma bsim_3152_00 : halts (TM_from_str "1RB---_0LC0LE_1LE0RD_1RC0RA_1LG1RF_1RC1LB_1RC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37839034). vm_cast_no_check (eq_refl (Some true)). Qed.
