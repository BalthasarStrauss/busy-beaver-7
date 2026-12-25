(* BSIM7_1042.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1042) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=443737099638 ops=86333355 p=12 *)
Lemma bsim_1042_00 : halts (TM_from_str "1RB0LF_0LC1RE_1LA0RD_1LA1RE_1RC0LC_---0LG_1RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86333371). vm_cast_no_check (eq_refl (Some true)). Qed.
