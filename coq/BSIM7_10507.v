(* BSIM7_10507.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10507) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101120003355 ops=44777988 p=12 *)
Lemma bsim_10507_00 : halts (TM_from_str "1RB1RF_1RC1LG_1RD1LE_1LE---_0LG0LF_1RA0LC_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44778004). vm_cast_no_check (eq_refl (Some true)). Qed.
