(* BSIM7_10450.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10450) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1266637495874915 ops=44564614 p=10 *)
Lemma bsim_10450_00 : halts (TM_from_str "1RB0RC_1RC0RF_1LD0LC_1RB1LE_1LB1RC_0RG1RA_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44564630). vm_cast_no_check (eq_refl (Some true)). Qed.
