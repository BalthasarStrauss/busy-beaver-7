(* BSIM7_10918.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10918) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=282927114542974 ops=46045375 p=12 *)
Lemma bsim_10918_00 : halts (TM_from_str "1RB1LA_0RC1LG_1LD0RG_1RE---_1RG1RF_0RD1RG_1LA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46045391). vm_cast_no_check (eq_refl (Some true)). Qed.
