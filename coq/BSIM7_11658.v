(* BSIM7_11658.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11658) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572135972174 ops=47496740 p=12 *)
Lemma bsim_11658_00 : halts (TM_from_str "1RB0LE_1RC0RD_0RD0RC_0LE1RC_1LF0RG_1LA1LE_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47496756). vm_cast_no_check (eq_refl (Some true)). Qed.
