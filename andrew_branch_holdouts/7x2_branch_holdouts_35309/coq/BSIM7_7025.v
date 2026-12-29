(* BSIM7_7025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13980155747 ops=242477572 p=11 *)
Lemma bsim_7025_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_0LB1RB_1LG---_1LC1LC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 242477588). vm_cast_no_check (eq_refl (Some true)). Qed.
