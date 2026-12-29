(* BSIM7_5635.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5635) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060084109 ops=88783930 p=9 *)
Lemma bsim_5635_00 : halts (TM_from_str "1RB0LC_1LC0RG_1RB1LD_0RE1LD_---1LF_1LA1RF_0LD0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
