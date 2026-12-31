(* BSIM7_17881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24264996374561 ops=25064232 p=10 *)
Lemma bsim_17881_00 : halts (TM_from_str "1RB0LB_0RC1RE_1LD0RB_0LD1LA_0LF1RF_1RC0RG_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25064248). vm_cast_no_check (eq_refl (Some true)). Qed.
