(* BSIM7_8831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69644138348169 ops=40708060 p=12 *)
Lemma bsim_8831_00 : halts (TM_from_str "1RB0RE_1RC0LD_0LD0RA_0LF1LA_1RA1RF_1LB1RG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40708076). vm_cast_no_check (eq_refl (Some true)). Qed.
