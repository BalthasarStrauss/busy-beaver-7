(* BSIM7_5565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824207 ops=88783883 p=9 *)
Lemma bsim_5565_00 : halts (TM_from_str "1RB0LF_1RC0RD_1LD---_0RC0RE_1LA1RE_1RF1LG_1LA1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783899). vm_cast_no_check (eq_refl (Some true)). Qed.
