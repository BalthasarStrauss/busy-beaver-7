(* BSIM7_3157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33702424860 ops=26225461 p=9 *)
Lemma bsim_3157_00 : halts (TM_from_str "1RB1LA_1RC1RE_1LD0RE_1LE1RD_0LG1RF_1RA0RD_---0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 26225477). vm_cast_no_check (eq_refl (Some true)). Qed.
