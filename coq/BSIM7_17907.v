(* BSIM7_17907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92792511844 ops=21673736 p=10 *)
Lemma bsim_17907_00 : halts (TM_from_str "1RB0LD_1RC1RE_0LA0RF_1LB1LE_1RF0LB_0RA0RG_1LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21673752). vm_cast_no_check (eq_refl (Some true)). Qed.
