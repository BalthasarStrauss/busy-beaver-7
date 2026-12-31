(* BSIM7_17253.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17253) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35301650009990 ops=24128780 p=10 *)
Lemma bsim_17253_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LD1RF_1RE0LD_0LA0LC_0RA0RG_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24128796). vm_cast_no_check (eq_refl (Some true)). Qed.
