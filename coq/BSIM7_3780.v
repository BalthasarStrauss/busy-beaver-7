(* BSIM7_3780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43182076678 ops=21082476 p=12 *)
Lemma bsim_3780_00 : halts (TM_from_str "1RB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0RC_---1RG_0LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21082492). vm_cast_no_check (eq_refl (Some true)). Qed.
