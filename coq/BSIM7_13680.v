(* BSIM7_13680.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72485554554300 ops=20817215 p=10 *)
Lemma bsim_13680_00 : halts (TM_from_str "1RB0RD_1LC1LB_1RA0LB_0RE1RA_0RG0RF_0LC1RF_---0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20817231). vm_cast_no_check (eq_refl (Some true)). Qed.
