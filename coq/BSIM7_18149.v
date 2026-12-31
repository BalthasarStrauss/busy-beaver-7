(* BSIM7_18149.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216842566997247 ops=20505244 p=12 *)
Lemma bsim_18149_00 : halts (TM_from_str "1RB0LE_1RC1RF_1LC0RD_0RA1LE_1LF1LB_1RG0LE_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505260). vm_cast_no_check (eq_refl (Some true)). Qed.
