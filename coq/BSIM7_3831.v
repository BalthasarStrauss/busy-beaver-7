(* BSIM7_3831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48630278453032 ops=26716927 p=12 *)
Lemma bsim_3831_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RD0LC_0RE0RA_0LB1RA_0RD0RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26716943). vm_cast_no_check (eq_refl (Some true)). Qed.
