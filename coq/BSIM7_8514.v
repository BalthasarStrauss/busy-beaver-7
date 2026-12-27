(* BSIM7_8514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27500830110 ops=40251374 p=8 *)
Lemma bsim_8514_00 : halts (TM_from_str "1RB1RG_1LC1RC_1RE0LD_1LC1LB_1LF1RB_0RA0RF_---1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40251390). vm_cast_no_check (eq_refl (Some true)). Qed.
