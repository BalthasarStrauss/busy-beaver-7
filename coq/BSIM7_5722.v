(* BSIM7_5722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176979402 ops=21075990 p=12 *)
Lemma bsim_5722_00 : halts (TM_from_str "1RB0RC_1LC1RA_1RG0RD_1LD0LE_1RF1LE_0RD1RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
