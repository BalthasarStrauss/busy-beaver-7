(* BSIM7_8580.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8580) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112192851595 ops=28753850 p=12 *)
Lemma bsim_8580_00 : halts (TM_from_str "1RB1RF_0LC0RD_0LG1LD_1RE1LC_---1RA_1RA1RG_1RF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28753866). vm_cast_no_check (eq_refl (Some true)). Qed.
