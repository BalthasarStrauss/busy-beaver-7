(* BSIM7_12518.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84173561205 ops=31002133 p=12 *)
Lemma bsim_12518_00 : halts (TM_from_str "1RB1LD_1LC0LC_1RG1LD_0LE1RF_0RF1LB_1RD1RE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31002149). vm_cast_no_check (eq_refl (Some true)). Qed.
