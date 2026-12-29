(* BSIM7_2672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10784974502 ops=19281860 p=12 *)
Lemma bsim_2672_00 : halts (TM_from_str "1RB1RF_0LC0RD_1LA1LB_0RE1RG_1LF1RF_1RC0LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 19281876). vm_cast_no_check (eq_refl (Some true)). Qed.
