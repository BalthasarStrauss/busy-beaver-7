(* BSIM7_4515.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4515) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52833653685 ops=20672895 p=12 *)
Lemma bsim_4515_00 : halts (TM_from_str "1RB1LC_0LC1RD_1LA1LB_1RE0RG_---1RF_1LD1RD_1RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20672911). vm_cast_no_check (eq_refl (Some true)). Qed.
