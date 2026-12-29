(* BSIM7_12369.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12369) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=201074665841457 ops=34975710 p=12 *)
Lemma bsim_12369_00 : halts (TM_from_str "1RB1LF_0LC0RF_0RA1RD_1RE---_1LF0RF_1RG0LF_0LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34975726). vm_cast_no_check (eq_refl (Some true)). Qed.
