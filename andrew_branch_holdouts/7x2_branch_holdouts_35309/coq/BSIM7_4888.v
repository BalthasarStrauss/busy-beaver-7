(* BSIM7_4888.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158250468689 ops=65000952 p=12 *)
Lemma bsim_4888_00 : halts (TM_from_str "1RB1RE_1LC0RC_0RD1LC_0RF1LE_1RA0LD_1RG---_1LG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65000968). vm_cast_no_check (eq_refl (Some true)). Qed.
