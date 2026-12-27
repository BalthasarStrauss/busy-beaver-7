(* BSIM7_4413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40219016065724 ops=22282813 p=12 *)
Lemma bsim_4413_00 : halts (TM_from_str "1RB0LE_1RC1RF_1LD0RE_1LB1LD_1RB0RF_0LG1RA_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22282829). vm_cast_no_check (eq_refl (Some true)). Qed.
