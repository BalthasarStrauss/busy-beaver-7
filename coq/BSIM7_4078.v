(* BSIM7_4078.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4078) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7397743055909 ops=29158413 p=12 *)
Lemma bsim_4078_00 : halts (TM_from_str "1RB0LB_1LC0LA_1LD0LB_0RE---_0RG0RF_1RE1RF_1LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29158429). vm_cast_no_check (eq_refl (Some true)). Qed.
