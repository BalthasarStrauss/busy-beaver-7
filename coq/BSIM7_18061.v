(* BSIM7_18061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17471910866987 ops=21471847 p=12 *)
Lemma bsim_18061_00 : halts (TM_from_str "1RB0RA_1LC0RA_0RD1LB_1LA1RE_0LG1LF_---0LB_1LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21471863). vm_cast_no_check (eq_refl (Some true)). Qed.
