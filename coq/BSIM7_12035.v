(* BSIM7_12035.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12035) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23031998272800 ops=32686668 p=4 *)
Lemma bsim_12035_00 : halts (TM_from_str "1RB1LC_1LC0RF_0RE0LD_1LC1LA_0LG1RA_1RE1RC_---1LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 32686684). vm_cast_no_check (eq_refl (Some true)). Qed.
