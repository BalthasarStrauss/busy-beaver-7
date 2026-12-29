(* BSIM7_2700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44684396142265 ops=20506166 p=12 *)
Lemma bsim_2700_00 : halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_1LE1LG_1LB0RC_1RG1LG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20506182). vm_cast_no_check (eq_refl (Some true)). Qed.
