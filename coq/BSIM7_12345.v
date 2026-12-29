(* BSIM7_12345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199226254116 ops=31922595 p=12 *)
Lemma bsim_12345_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LD1LC_0LE0LG_1LA0LC_0RE0RE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31922611). vm_cast_no_check (eq_refl (Some true)). Qed.
