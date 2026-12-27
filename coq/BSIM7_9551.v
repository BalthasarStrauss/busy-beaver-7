(* BSIM7_9551.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48081578903261 ops=42662940 p=12 *)
Lemma bsim_9551_00 : halts (TM_from_str "1RB0RE_1RC0LD_1LB1LA_0LA0LC_0LF0RF_1RG1RF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42662956). vm_cast_no_check (eq_refl (Some true)). Qed.
