(* BSIM7_9147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101720512416433 ops=30424448 p=12 *)
Lemma bsim_9147_00 : halts (TM_from_str "1RB0LC_0RC0RB_1LD0RE_1LE1RE_0LF0RA_1RC0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30424464). vm_cast_no_check (eq_refl (Some true)). Qed.
