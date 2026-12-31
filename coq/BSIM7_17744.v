(* BSIM7_17744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301633560964 ops=24883587 p=12 *)
Lemma bsim_17744_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1LF_0LG---_0RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24883603). vm_cast_no_check (eq_refl (Some true)). Qed.
