(* BSIM7_10929.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10929) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199021013748566 ops=46123483 p=10 *)
Lemma bsim_10929_00 : halts (TM_from_str "1RB0RF_1RC1RA_1LD0RB_0LF0RE_---1LC_1LA1LG_0LE0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46123499). vm_cast_no_check (eq_refl (Some true)). Qed.
