(* BSIM7_1433.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=299516236020 ops=2416096 p=12 *)
Lemma bsim_1433_00 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2416112). vm_cast_no_check (eq_refl (Some true)). Qed.
