(* BSIM7_15586.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57410554745 ops=25742142 p=12 *)
Lemma bsim_15586_00 : halts (TM_from_str "1RB1RE_1RC0RE_1LD0RA_1LE1RD_0RA1LF_---0LG_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25742158). vm_cast_no_check (eq_refl (Some true)). Qed.
