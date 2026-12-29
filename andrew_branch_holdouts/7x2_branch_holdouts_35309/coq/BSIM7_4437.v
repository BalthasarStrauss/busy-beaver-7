(* BSIM7_4437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59734357628 ops=54137323 p=12 *)
Lemma bsim_4437_00 : halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_---1LB_1LF1RE_0LE0LA_0RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54137339). vm_cast_no_check (eq_refl (Some true)). Qed.
