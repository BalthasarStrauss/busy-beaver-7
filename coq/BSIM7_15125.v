(* BSIM7_15125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30130358691135 ops=22248369 p=12 *)
Lemma bsim_15125_00 : halts (TM_from_str "1RB0RF_0RC1LA_0LD1RD_1LE0LB_1RB0LC_1LC1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22248385). vm_cast_no_check (eq_refl (Some true)). Qed.
