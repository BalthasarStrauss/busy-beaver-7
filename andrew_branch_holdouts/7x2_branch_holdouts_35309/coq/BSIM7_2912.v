(* BSIM7_2912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36097868649 ops=26147761 p=12 *)
Lemma bsim_2912_00 : halts (TM_from_str "1RB1RA_1LC1RF_0LE1RD_---0RB_1LD0LF_1LG0RB_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.
