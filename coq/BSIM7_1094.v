(* BSIM7_1094.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1094) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43389150718 ops=21080065 p=12 *)
Lemma bsim_1094_00 : halts (TM_from_str "1RB0LD_1LC0RG_1LA1RC_1RA0LE_1RE1RF_1LD0RC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21080081). vm_cast_no_check (eq_refl (Some true)). Qed.
