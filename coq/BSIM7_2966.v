(* BSIM7_2966.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2966) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12272867626826 ops=25127516 p=12 *)
Lemma bsim_2966_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RE_0RA1LC_---0LD_0LG0RF_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25127532). vm_cast_no_check (eq_refl (Some true)). Qed.
