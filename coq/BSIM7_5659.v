(* BSIM7_5659.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102935842919 ops=35738247 p=9 *)
Lemma bsim_5659_00 : halts (TM_from_str "1RB---_1RC1LF_0RD0RG_0LE1RB_1LD0LA_1LB0LF_0RE0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35738263). vm_cast_no_check (eq_refl (Some true)). Qed.
