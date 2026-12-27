(* BSIM7_4150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13071865037637 ops=20872757 p=12 *)
Lemma bsim_4150_00 : halts (TM_from_str "1RB0RG_0RC1RF_0LD0RF_1LE0LE_1LA1LC_0RB0RA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20872773). vm_cast_no_check (eq_refl (Some true)). Qed.
