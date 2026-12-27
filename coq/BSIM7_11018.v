(* BSIM7_11018.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11018) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53251433168 ops=21219487 p=12 *)
Lemma bsim_11018_00 : halts (TM_from_str "1RB1RC_0LC1RF_0RA1LD_1LC0LE_1LB1RC_1RG1LA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21219503). vm_cast_no_check (eq_refl (Some true)). Qed.
