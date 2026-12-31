(* BSIM7_16153.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46837848070015 ops=20574703 p=7 *)
Lemma bsim_16153_00 : halts (TM_from_str "1RB0LD_1RC1RF_1LA1LC_---1LE_0LC1RG_1RG0RC_1RE0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20574719). vm_cast_no_check (eq_refl (Some true)). Qed.
