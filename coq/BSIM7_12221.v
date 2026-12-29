(* BSIM7_12221.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12221) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=225477768846 ops=38961978 p=8 *)
Lemma bsim_12221_00 : halts (TM_from_str "1RB1RF_1LC0LF_---0LD_1LE0LG_1RE0RA_1LC1RA_0LC0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38961994). vm_cast_no_check (eq_refl (Some true)). Qed.
