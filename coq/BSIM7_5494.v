(* BSIM7_5494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104455796639 ops=35025963 p=11 *)
Lemma bsim_5494_00 : halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_0LF1LE_0LD1RA_1LG1LB_1RB---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 35025979). vm_cast_no_check (eq_refl (Some true)). Qed.
