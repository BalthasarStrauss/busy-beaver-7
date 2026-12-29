(* BSIM7_4799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=235360660371 ops=7058559 p=11 *)
Lemma bsim_4799_00 : halts (TM_from_str "1RB1LF_0RC1LF_0RD0RA_1LE1RG_1LA---_1RC0LF_1RE0RF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 7058575). vm_cast_no_check (eq_refl (Some true)). Qed.
