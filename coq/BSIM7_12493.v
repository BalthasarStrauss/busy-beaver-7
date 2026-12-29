(* BSIM7_12493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58524790594538 ops=28291119 p=12 *)
Lemma bsim_12493_00 : halts (TM_from_str "1RB1RF_1LC0RG_1LD1LB_1LE0LD_0RA0LA_0LC1RF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28291135). vm_cast_no_check (eq_refl (Some true)). Qed.
