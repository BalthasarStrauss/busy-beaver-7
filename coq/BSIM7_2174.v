(* BSIM7_2174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51077172893852 ops=30717046 p=12 *)
Lemma bsim_2174_00 : halts (TM_from_str "1RB---_1RC1LD_1LD1RF_1RE0LD_0LB0RB_0RB0RG_1RG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30717062). vm_cast_no_check (eq_refl (Some true)). Qed.
