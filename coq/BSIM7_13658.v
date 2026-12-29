(* BSIM7_13658.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13658) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19487777054048 ops=22296263 p=12 *)
Lemma bsim_13658_00 : halts (TM_from_str "1RB0LD_1RC1RE_1RD1RG_1LA1LD_0LF0RA_---1RA_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22296279). vm_cast_no_check (eq_refl (Some true)). Qed.
