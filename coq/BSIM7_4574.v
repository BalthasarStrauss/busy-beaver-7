(* BSIM7_4574.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82476507535 ops=27905644 p=12 *)
Lemma bsim_4574_00 : halts (TM_from_str "1RB0RG_1LC1RA_1RF1LD_0LE1LC_0RC1LA_---0RC_1RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27905660). vm_cast_no_check (eq_refl (Some true)). Qed.
