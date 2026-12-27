(* BSIM7_11406.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11406) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284347605523472 ops=47241697 p=12 *)
Lemma bsim_11406_00 : halts (TM_from_str "1RB1RF_1LC0LD_---1LD_1LE1LB_1RA0LG_0RE0LD_1RF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47241713). vm_cast_no_check (eq_refl (Some true)). Qed.
