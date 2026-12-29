(* BSIM7_14151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39002123305981 ops=22886033 p=12 *)
Lemma bsim_14151_00 : halts (TM_from_str "1RB0LD_1RC---_0RD0RF_1LE1RC_0LA1LG_0RB0RF_0LC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22886049). vm_cast_no_check (eq_refl (Some true)). Qed.
