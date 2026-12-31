(* BSIM7_16402.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184430810943 ops=21648086 p=10 *)
Lemma bsim_16402_00 : halts (TM_from_str "1RB1RF_1RC1RB_1LD0RB_1RA1LE_1LG1LD_0RB1RG_---0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21648102). vm_cast_no_check (eq_refl (Some true)). Qed.
