(* BSIM7_1485.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1485) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=4626115166 ops=2737504 p=7 *)
Lemma bsim_1485_00 : ~ halts (TM_from_str "1RB1RF_1RC0LB_0RD0RE_1LD1LB_0RG1RF_0RC1RA_0LE---") c0.
Proof. apply (accel_nonhalts _ 7 (N.to_nat 200000) 2737520). vm_cast_no_check (eq_refl (Some false)). Qed.
