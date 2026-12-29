(* BSIM7_14530.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14530) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49597257912042 ops=24636504 p=12 *)
Lemma bsim_14530_00 : halts (TM_from_str "1RB0RE_0RC0RB_1LD1LA_1LE1LC_0LG0LF_0LC---_1RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24636520). vm_cast_no_check (eq_refl (Some true)). Qed.
