(* BSIM7_14522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140601679207012 ops=23879334 p=12 *)
Lemma bsim_14522_00 : halts (TM_from_str "1RB0LC_0LA0RD_1LA0RB_1RE0RC_1LA1RF_0RC0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23879350). vm_cast_no_check (eq_refl (Some true)). Qed.
