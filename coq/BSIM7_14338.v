(* BSIM7_14338.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14338) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40696683062212 ops=22387030 p=12 *)
Lemma bsim_14338_00 : halts (TM_from_str "1RB0RE_1LC1RD_1LD0LC_1RE0RG_0LF0LB_---0RA_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22387046). vm_cast_no_check (eq_refl (Some true)). Qed.
