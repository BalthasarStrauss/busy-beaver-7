(* BSIM7_5946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610632998 ops=24826835 p=12 *)
Lemma bsim_5946_00 : halts (TM_from_str "1RB0LD_0LC0RA_1LF0LD_1LE1RB_1LB0RF_1RE1LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
