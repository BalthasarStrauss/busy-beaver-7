(* BSIM7_2160.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2160) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63628959361739 ops=30582494 p=7 *)
Lemma bsim_2160_00 : halts (TM_from_str "1RB0LA_0RC1RE_1LD1RF_0LD1LA_1RB1RG_0RG---_1RE1RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30582510). vm_cast_no_check (eq_refl (Some true)). Qed.
