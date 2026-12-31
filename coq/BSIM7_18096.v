(* BSIM7_18096.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18096) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186796487 ops=21075990 p=12 *)
Lemma bsim_18096_00 : halts (TM_from_str "1RB0RG_0RC1RA_1LD0LF_0RE0LF_---1LC_1RB1LF_1RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
