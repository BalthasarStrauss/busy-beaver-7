(* BSIM7_2409.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2409) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19153995052700 ops=33300851 p=12 *)
Lemma bsim_2409_00 : halts (TM_from_str "1RB0RF_0LC0RE_1LA1LD_0LC1LG_1RF0LG_---1RA_1LE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33300867). vm_cast_no_check (eq_refl (Some true)). Qed.
