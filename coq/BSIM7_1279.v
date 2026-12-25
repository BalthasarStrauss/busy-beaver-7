(* BSIM7_1279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1480028402452 ops=20324019 p=10 *)
Lemma bsim_1279_00 : halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RA1LF_1RA1RA_0LC0LG_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20324035). vm_cast_no_check (eq_refl (Some true)). Qed.
