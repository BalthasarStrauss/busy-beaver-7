(* BSIM7_17826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28557608883974 ops=24119367 p=12 *)
Lemma bsim_17826_00 : halts (TM_from_str "1RB1LE_1RC0RA_0RD1RE_1LB---_0RF0LG_1LG1RA_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24119383). vm_cast_no_check (eq_refl (Some true)). Qed.
