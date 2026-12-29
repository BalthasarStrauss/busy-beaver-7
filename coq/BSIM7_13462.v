(* BSIM7_13462.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13462) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76359390557253 ops=42040272 p=12 *)
Lemma bsim_13462_00 : halts (TM_from_str "1RB0RD_1LC0RE_0RD0LC_1LB1RD_1RF1RA_1RC1RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42040288). vm_cast_no_check (eq_refl (Some true)). Qed.
