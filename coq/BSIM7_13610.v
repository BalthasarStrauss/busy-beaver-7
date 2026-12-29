(* BSIM7_13610.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1023089576500 ops=20821339 p=2 *)
Lemma bsim_13610_00 : halts (TM_from_str "1RB1RB_1RC0RA_1LD0RB_1LE0LC_0LF0LG_0RB1LC_1LE---") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 20821355). vm_cast_no_check (eq_refl (Some true)). Qed.
