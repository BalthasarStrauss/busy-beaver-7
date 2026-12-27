(* BSIM7_1797.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107042274037311 ops=26262936 p=10 *)
Lemma bsim_1797_00 : halts (TM_from_str "1RB1LE_1RC1RG_1RD0LC_1LE0RF_1LC0RA_0RA1RA_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26262952). vm_cast_no_check (eq_refl (Some true)). Qed.
