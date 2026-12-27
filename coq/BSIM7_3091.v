(* BSIM7_3091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=201685759734 ops=36999168 p=12 *)
Lemma bsim_3091_00 : halts (TM_from_str "1RB0LC_1LA1RG_0LD0LB_1RE0RG_1RF1RC_1RC---_1LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36999184). vm_cast_no_check (eq_refl (Some true)). Qed.
