(* BSIM7_15487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9088556677771 ops=23622468 p=12 *)
Lemma bsim_15487_00 : halts (TM_from_str "1RB0LD_1RC0RB_0LA1RB_1LF1RE_1LA---_0LA0LG_1LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23622484). vm_cast_no_check (eq_refl (Some true)). Qed.
