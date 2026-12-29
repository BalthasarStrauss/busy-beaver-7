(* BSIM7_14003.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14003) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61037484420114 ops=23365829 p=12 *)
Lemma bsim_14003_00 : halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1LB0LD_1RF0RA_0LG0LE_0RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23365845). vm_cast_no_check (eq_refl (Some true)). Qed.
