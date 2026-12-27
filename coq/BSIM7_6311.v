(* BSIM7_6311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7397743055937 ops=29158411 p=12 *)
Lemma bsim_6311_00 : halts (TM_from_str "1RB0LB_1LC0LA_1LD0LB_0RE---_0RG0RF_1RE1RF_1LB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29158427). vm_cast_no_check (eq_refl (Some true)). Qed.
