(* BSIM7_14015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6934749153004 ops=23417642 p=11 *)
Lemma bsim_14015_00 : halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0RE0LC_1LA0LG_1RA1RF_---1LF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 23417658). vm_cast_no_check (eq_refl (Some true)). Qed.
