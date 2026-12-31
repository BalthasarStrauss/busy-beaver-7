(* BSIM7_16552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19487777054072 ops=22296263 p=12 *)
Lemma bsim_16552_00 : halts (TM_from_str "1RB0LD_1RC1RE_1RD1RG_1LA1LD_0LF0RA_---1RA_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22296279). vm_cast_no_check (eq_refl (Some true)). Qed.
