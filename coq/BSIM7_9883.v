(* BSIM7_9883.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9883) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125534194402067 ops=43251014 p=12 *)
Lemma bsim_9883_00 : halts (TM_from_str "1RB0RD_1RC1RF_1LD0RA_0RG1LE_---0RB_1RA1LG_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43251030). vm_cast_no_check (eq_refl (Some true)). Qed.
