(* BSIM7_7104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141137515551646 ops=22486926 p=12 *)
Lemma bsim_7104_00 : halts (TM_from_str "1RB1LE_1LC1RF_1RA0LD_0RB0LB_1LG1LA_1RE0RB_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22486942). vm_cast_no_check (eq_refl (Some true)). Qed.
