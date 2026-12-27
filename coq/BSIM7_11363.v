(* BSIM7_11363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179252565752 ops=47007942 p=12 *)
Lemma bsim_11363_00 : halts (TM_from_str "1RB0RC_0LC0LD_1RD1LC_---1RE_1RF0LG_1RA1LA_0RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47007958). vm_cast_no_check (eq_refl (Some true)). Qed.
