(* BSIM7_6603.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6603) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=599964104382137 ops=35139954 p=10 *)
Lemma bsim_6603_00 : halts (TM_from_str "1RB0RA_0LC1LC_1RE1LD_0LB1LB_0RA1RF_0RG1LA_---1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35139970). vm_cast_no_check (eq_refl (Some true)). Qed.
