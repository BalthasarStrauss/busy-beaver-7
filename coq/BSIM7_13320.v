(* BSIM7_13320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8702633650191 ops=22613141 p=8 *)
Lemma bsim_13320_00 : halts (TM_from_str "1RB0LE_0RC1LA_1RD0LA_1LB1RF_0RB1LE_1RG0RD_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22613157). vm_cast_no_check (eq_refl (Some true)). Qed.
