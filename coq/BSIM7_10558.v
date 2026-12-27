(* BSIM7_10558.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10558) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11931332865715 ops=22611654 p=7 *)
Lemma bsim_10558_00 : halts (TM_from_str "1RB1LA_1RC0RB_1RD0LA_1LE---_0LF1RE_0LG0RD_1RA0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22611670). vm_cast_no_check (eq_refl (Some true)). Qed.
