(* BSIM7_12746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172709230996802 ops=36395727 p=10 *)
Lemma bsim_12746_00 : halts (TM_from_str "1RB0LG_1LC0RD_1LA1LD_1RE1LA_1RG0RF_---1RC_0RB0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36395743). vm_cast_no_check (eq_refl (Some true)). Qed.
