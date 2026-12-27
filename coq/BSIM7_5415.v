(* BSIM7_5415.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18750273900983 ops=28866288 p=12 *)
Lemma bsim_5415_00 : halts (TM_from_str "1RB0LC_1LC1RD_1LA1LC_0LF1RE_1RG0LB_1RD0RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28866304). vm_cast_no_check (eq_refl (Some true)). Qed.
