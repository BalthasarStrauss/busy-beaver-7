(* BSIM7_10392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2046950726485 ops=44368759 p=6 *)
Lemma bsim_10392_00 : halts (TM_from_str "1RB1RF_0LC1RA_1LD1LC_1LE0LF_0RB1LG_0LB0RA_0LD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44368775). vm_cast_no_check (eq_refl (Some true)). Qed.
