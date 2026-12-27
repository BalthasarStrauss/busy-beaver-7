(* BSIM7_8078.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8078) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586361991595 ops=32465850 p=12 *)
Lemma bsim_8078_00 : halts (TM_from_str "1RB0LC_1LA1RG_0LD0LC_0RE1RB_0RF---_1LG0LB_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32465866). vm_cast_no_check (eq_refl (Some true)). Qed.
