(* BSIM7_17356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40077224918 ops=24295341 p=12 *)
Lemma bsim_17356_00 : halts (TM_from_str "1RB0RF_1LC0RD_0LA1LD_1RE0RG_---1RA_0LB1LG_0RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24295357). vm_cast_no_check (eq_refl (Some true)). Qed.
