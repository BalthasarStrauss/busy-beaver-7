(* BSIM7_18377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28453721187 ops=23029761 p=12 *)
Lemma bsim_18377_00 : halts (TM_from_str "1RB0LB_1LA1LC_1LD1RC_---1LE_1LG0RF_1LB1RE_1RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029777). vm_cast_no_check (eq_refl (Some true)). Qed.
