(* BSIM7_14967.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20617611148715 ops=24099476 p=12 *)
Lemma bsim_14967_00 : halts (TM_from_str "1RB0LF_1RC1LG_0RD0RF_1RE1RB_1LF0LF_0RB0LE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24099492). vm_cast_no_check (eq_refl (Some true)). Qed.
