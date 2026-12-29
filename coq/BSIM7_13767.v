(* BSIM7_13767.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24429095580758 ops=21593496 p=10 *)
Lemma bsim_13767_00 : halts (TM_from_str "1RB0LF_1RC1RG_0RD0RE_1LE1LA_1LF0RF_0LA0RE_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21593512). vm_cast_no_check (eq_refl (Some true)). Qed.
