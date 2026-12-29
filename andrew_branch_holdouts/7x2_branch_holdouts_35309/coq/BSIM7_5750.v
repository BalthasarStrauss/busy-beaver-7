(* BSIM7_5750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060058325 ops=88783930 p=9 *)
Lemma bsim_5750_00 : halts (TM_from_str "1RB0RE_1LC---_1LD1LC_1RE0LA_0LB0RF_0LE0RG_1LD1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
