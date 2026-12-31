(* BSIM7_16642.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50535525732593 ops=22571798 p=12 *)
Lemma bsim_16642_00 : halts (TM_from_str "1RB---_1LC0LC_1LD1LC_0RE1LB_1RA1RF_0RG1RD_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22571814). vm_cast_no_check (eq_refl (Some true)). Qed.
