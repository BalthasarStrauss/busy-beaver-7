(* BSIM7_8785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1331459576189 ops=40506130 p=9 *)
Lemma bsim_8785_00 : halts (TM_from_str "1RB1RF_1LC0LG_1LE0RD_0LB0LC_1LF1LD_1RA0RF_---1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 40506146). vm_cast_no_check (eq_refl (Some true)). Qed.
