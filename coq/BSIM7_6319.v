(* BSIM7_6319.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6319) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27441719095079 ops=29850333 p=12 *)
Lemma bsim_6319_00 : halts (TM_from_str "1RB1LE_1RC1RF_0RD0RG_1LE1LD_1LA1LC_---1RB_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850349). vm_cast_no_check (eq_refl (Some true)). Qed.
