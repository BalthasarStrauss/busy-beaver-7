(* BSIM7_12069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79988830872181 ops=36789407 p=10 *)
Lemma bsim_12069_00 : halts (TM_from_str "1RB0LD_1RC1RE_1RD0RA_1LA1LD_1RF0RB_1RG1LB_---1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36789423). vm_cast_no_check (eq_refl (Some true)). Qed.
