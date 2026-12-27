(* BSIM7_2969.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2969) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135333553324493 ops=25885178 p=12 *)
Lemma bsim_2969_00 : halts (TM_from_str "1RB0LA_1RC1LA_0LB0RD_0RE1LD_1LC0RF_1LA0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25885194). vm_cast_no_check (eq_refl (Some true)). Qed.
