(* BSIM7_12729.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98604599634 ops=34314095 p=12 *)
Lemma bsim_12729_00 : halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RB1RE_0RC0RF_0RG0RC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34314111). vm_cast_no_check (eq_refl (Some true)). Qed.
