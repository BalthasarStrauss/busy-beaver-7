(* BSIM7_5701.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5701) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=586355641907454 ops=36193412 p=12 *)
Lemma bsim_5701_00 : halts (TM_from_str "1RB---_0RC0RE_1RD0LG_0RE0RG_1LE1RF_1LC0LF_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36193428). vm_cast_no_check (eq_refl (Some true)). Qed.
