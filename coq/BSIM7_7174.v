(* BSIM7_7174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60883646475910 ops=31041271 p=12 *)
Lemma bsim_7174_00 : halts (TM_from_str "1RB0RA_0LC1RF_---1LD_1LE1LC_0LF0RF_1RA1LG_0RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31041287). vm_cast_no_check (eq_refl (Some true)). Qed.
