(* BSIM7_7549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610633005 ops=24246707 p=12 *)
Lemma bsim_7549_00 : halts (TM_from_str "1RB0LB_1LC1RF_1LF0RD_1RC1LE_0RC---_0LG0RA_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.
