(* BSIM7_18744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14449358102028 ops=24609649 p=8 *)
Lemma bsim_18744_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LA0LE_1RB1LF_1LG0LC_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24609665). vm_cast_no_check (eq_refl (Some true)). Qed.
