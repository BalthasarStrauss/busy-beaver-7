(* BSIM7_6750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107557980073207 ops=32036282 p=7 *)
Lemma bsim_6750_00 : halts (TM_from_str "1RB0LF_1RC1RD_1LD0LG_0RC1LE_0RF0RE_0LD1LG_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 32036298). vm_cast_no_check (eq_refl (Some true)). Qed.
