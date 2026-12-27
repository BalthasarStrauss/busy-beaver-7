(* BSIM7_2837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171387751704858 ops=35655977 p=12 *)
Lemma bsim_2837_00 : halts (TM_from_str "1RB1LE_1LC0RB_1RD1LA_1LF1RB_0LD1RF_0RC0LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35655993). vm_cast_no_check (eq_refl (Some true)). Qed.
