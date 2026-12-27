(* BSIM7_2955.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2955) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31531450410007 ops=24134338 p=12 *)
Lemma bsim_2955_00 : halts (TM_from_str "1RB1RD_1RC0LE_1LA0LC_---1LC_1LC1RF_0RG0RA_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134354). vm_cast_no_check (eq_refl (Some true)). Qed.
