(* BSIM7_1178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51141329412 ops=21676714 p=6 *)
Lemma bsim_1178_00 : halts (TM_from_str "1RB0RF_1RC1RB_0RD0LE_1LE1RG_0LB1LA_---1LD_1RA0RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21676730). vm_cast_no_check (eq_refl (Some true)). Qed.
