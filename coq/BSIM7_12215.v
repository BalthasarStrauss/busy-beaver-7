(* BSIM7_12215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58916817104 ops=38523034 p=12 *)
Lemma bsim_12215_00 : halts (TM_from_str "1RB1RF_1RC0LG_1LD1RB_1RA1LE_1LC0RD_---0LE_0RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38523050). vm_cast_no_check (eq_refl (Some true)). Qed.
