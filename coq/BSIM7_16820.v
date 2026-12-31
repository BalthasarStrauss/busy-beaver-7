(* BSIM7_16820.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=164671254880097 ops=23042101 p=12 *)
Lemma bsim_16820_00 : halts (TM_from_str "1RB0RF_0RC1RD_0LD1RC_1LE0RG_---0LF_0LG1LG_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
