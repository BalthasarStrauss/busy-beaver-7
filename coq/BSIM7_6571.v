(* BSIM7_6571.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103527200761617 ops=31440734 p=12 *)
Lemma bsim_6571_00 : halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1RG0LE_0LD1LF_0RB1RD_0RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31440750). vm_cast_no_check (eq_refl (Some true)). Qed.
