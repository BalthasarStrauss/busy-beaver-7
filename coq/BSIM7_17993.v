(* BSIM7_17993.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7075359030599 ops=22466212 p=12 *)
Lemma bsim_17993_00 : halts (TM_from_str "1RB0LC_0LC0LA_1RD1LB_1RE0RG_1LA1RF_1RD---_0RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22466228). vm_cast_no_check (eq_refl (Some true)). Qed.
