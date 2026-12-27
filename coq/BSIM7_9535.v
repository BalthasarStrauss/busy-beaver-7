(* BSIM7_9535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571985733969 ops=42645273 p=12 *)
Lemma bsim_9535_00 : halts (TM_from_str "1RB0RC_0LC0LB_1RD1LB_1RE---_1RG1RF_1RE0LG_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42645289). vm_cast_no_check (eq_refl (Some true)). Qed.
