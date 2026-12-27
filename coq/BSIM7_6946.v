(* BSIM7_6946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24733731669 ops=21346980 p=10 *)
Lemma bsim_6946_00 : halts (TM_from_str "1RB---_1LC1RB_1RF1LD_1LE0RF_0RB0LG_0LE1RC_0LA1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21346996). vm_cast_no_check (eq_refl (Some true)). Qed.
