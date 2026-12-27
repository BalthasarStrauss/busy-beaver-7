(* BSIM7_8151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79988834118391 ops=36789407 p=10 *)
Lemma bsim_8151_00 : halts (TM_from_str "1RB0LD_1RC1RE_1RD0RA_1LA1LD_1RF0RB_0RG1LB_---1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36789423). vm_cast_no_check (eq_refl (Some true)). Qed.
