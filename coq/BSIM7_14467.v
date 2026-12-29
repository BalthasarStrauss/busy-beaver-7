(* BSIM7_14467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43246122324634 ops=25148693 p=7 *)
Lemma bsim_14467_00 : halts (TM_from_str "1RB1LC_1RC1LA_1LD0RG_0LF1LE_---0LC_0LG1LB_0RA0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25148709). vm_cast_no_check (eq_refl (Some true)). Qed.
