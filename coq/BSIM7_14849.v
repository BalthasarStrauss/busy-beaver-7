(* BSIM7_14849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43206412541 ops=21075990 p=12 *)
Lemma bsim_14849_00 : halts (TM_from_str "1RB1LA_0RC1LD_1LC0LA_1RE0RB_---1RF_1RB1RG_1RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
