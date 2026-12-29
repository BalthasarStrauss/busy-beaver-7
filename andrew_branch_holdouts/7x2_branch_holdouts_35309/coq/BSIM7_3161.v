(* BSIM7_3161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33702419419 ops=26225461 p=9 *)
Lemma bsim_3161_00 : halts (TM_from_str "1RB1LA_1RC1RE_1RD0RG_1LE1RD_0LG1RF_1RA0RD_---0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 26225477). vm_cast_no_check (eq_refl (Some true)). Qed.
