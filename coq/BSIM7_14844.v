(* BSIM7_14844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80608108575330 ops=20745022 p=8 *)
Lemma bsim_14844_00 : halts (TM_from_str "1RB1RE_1RC1RA_1LD0RF_0LE1LD_1RA0LC_1RA1RG_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20745038). vm_cast_no_check (eq_refl (Some true)). Qed.
