(* BSIM7_11897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93735448839 ops=33226091 p=6 *)
Lemma bsim_11897_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA1RA_0RE0LD_0LC0RG_1RE1RF_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33226107). vm_cast_no_check (eq_refl (Some true)). Qed.
