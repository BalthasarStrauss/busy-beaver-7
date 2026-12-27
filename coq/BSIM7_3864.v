(* BSIM7_3864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43268070567 ops=31842296 p=8 *)
Lemma bsim_3864_00 : halts (TM_from_str "1RB0LF_0RC1RF_1RD1LA_1RE1RA_1LC1LE_0LG0RC_---0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31842312). vm_cast_no_check (eq_refl (Some true)). Qed.
