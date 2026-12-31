(* BSIM7_17657.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17657) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76804228573 ops=23620731 p=12 *)
Lemma bsim_17657_00 : halts (TM_from_str "1RB1LB_0LC1RF_1LA1LD_1RE0RA_0RB1RD_1RD0RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23620747). vm_cast_no_check (eq_refl (Some true)). Qed.
