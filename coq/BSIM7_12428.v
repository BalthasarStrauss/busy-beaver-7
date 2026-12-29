(* BSIM7_12428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176979383 ops=21075990 p=12 *)
Lemma bsim_12428_00 : halts (TM_from_str "1RB0RG_0RC1RA_1LD0LF_1LE---_1LC0LF_1RB1LF_1RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
