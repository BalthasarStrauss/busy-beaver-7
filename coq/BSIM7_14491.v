(* BSIM7_14491.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14491) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35457435323307 ops=20294184 p=12 *)
Lemma bsim_14491_00 : halts (TM_from_str "1RB0RG_1LC0LF_---0LD_0RE1LE_1LF1RF_1RA0LB_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20294200). vm_cast_no_check (eq_refl (Some true)). Qed.
