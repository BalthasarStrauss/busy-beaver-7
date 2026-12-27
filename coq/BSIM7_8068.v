(* BSIM7_8068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60703913342965 ops=31189401 p=8 *)
Lemma bsim_8068_00 : halts (TM_from_str "1RB0RA_1RC1RA_0LD1RA_0LF1LE_1LC1LD_1LA0LG_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31189417). vm_cast_no_check (eq_refl (Some true)). Qed.
