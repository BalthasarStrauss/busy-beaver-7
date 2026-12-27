(* BSIM7_1813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10122837478856 ops=26489828 p=12 *)
Lemma bsim_1813_00 : halts (TM_from_str "1RB0RF_1RC1RF_1LD---_1LF1RE_1LG0RC_1RA0LD_0RF0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26489844). vm_cast_no_check (eq_refl (Some true)). Qed.
