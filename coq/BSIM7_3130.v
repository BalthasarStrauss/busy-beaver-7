(* BSIM7_3130.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3130) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=511762808946832 ops=37616630 p=6 *)
Lemma bsim_3130_00 : halts (TM_from_str "1RB---_0LC1RC_1RF0RD_0RE1RA_1RC0LG_1LE0RE_1LF1RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37616646). vm_cast_no_check (eq_refl (Some true)). Qed.
