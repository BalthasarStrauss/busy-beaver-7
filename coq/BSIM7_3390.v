(* BSIM7_3390.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128703635394937 ops=38832986 p=12 *)
Lemma bsim_3390_00 : halts (TM_from_str "1RB1RE_1RC0RB_1RD0RG_0LA1RE_0LF1RB_0LD1LF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38833002). vm_cast_no_check (eq_refl (Some true)). Qed.
