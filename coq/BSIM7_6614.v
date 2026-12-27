(* BSIM7_6614.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6614) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=359361454719 ops=36042771 p=8 *)
Lemma bsim_6614_00 : halts (TM_from_str "1RB0LA_1LC0LE_1RD0LB_1RE1RD_1RF0RD_1LA1RG_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36042787). vm_cast_no_check (eq_refl (Some true)). Qed.
