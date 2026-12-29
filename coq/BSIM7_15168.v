(* BSIM7_15168.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54246897780 ops=26172761 p=12 *)
Lemma bsim_15168_00 : halts (TM_from_str "1RB0RB_1LC0RD_1LF1RD_1RC1LE_1RA0RF_---0LG_1LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26172777). vm_cast_no_check (eq_refl (Some true)). Qed.
