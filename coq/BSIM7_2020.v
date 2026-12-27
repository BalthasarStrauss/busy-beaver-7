(* BSIM7_2020.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2020) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35032598001408 ops=29072774 p=12 *)
Lemma bsim_2020_00 : halts (TM_from_str "1RB0RA_1LC1RF_1LD1LC_1LE0LC_1RF0RC_---1RG_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29072790). vm_cast_no_check (eq_refl (Some true)). Qed.
