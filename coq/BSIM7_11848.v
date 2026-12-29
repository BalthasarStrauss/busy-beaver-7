(* BSIM7_11848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18294497580862 ops=29934005 p=12 *)
Lemma bsim_11848_00 : halts (TM_from_str "1RB1RA_1RC1RG_1LD1LE_1RF1LC_1LC0LC_---1RA_0RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29934021). vm_cast_no_check (eq_refl (Some true)). Qed.
