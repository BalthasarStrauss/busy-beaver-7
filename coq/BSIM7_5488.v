(* BSIM7_5488.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12631941795624 ops=34874899 p=12 *)
Lemma bsim_5488_00 : halts (TM_from_str "1RB0RG_0LC0LG_1RE1LD_1LC1LF_0RA1RF_0LB0LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34874915). vm_cast_no_check (eq_refl (Some true)). Qed.
