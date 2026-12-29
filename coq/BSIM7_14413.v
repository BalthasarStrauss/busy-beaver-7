(* BSIM7_14413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181766625122 ops=20942614 p=10 *)
Lemma bsim_14413_00 : halts (TM_from_str "1RB0LE_0LC1RA_0RE1LD_0RD1LC_0LF1LA_1RD0LG_0LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20942630). vm_cast_no_check (eq_refl (Some true)). Qed.
