(* BSIM7_12685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153774867714407 ops=28724536 p=12 *)
Lemma bsim_12685_00 : halts (TM_from_str "1RB1LB_1RC0LD_1RD0RF_1LE0LE_0RC0LF_0LA0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28724552). vm_cast_no_check (eq_refl (Some true)). Qed.
