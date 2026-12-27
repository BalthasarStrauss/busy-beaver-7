(* BSIM7_5001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=727022060303818 ops=24254581 p=12 *)
Lemma bsim_5001_00 : halts (TM_from_str "1RB1LA_0RC1RG_0RD0LG_0RE0LA_1RF0RB_1RG---_1LD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24254597). vm_cast_no_check (eq_refl (Some true)). Qed.
