(* BSIM7_9804.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9804) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121893403895471 ops=42989283 p=10 *)
Lemma bsim_9804_00 : halts (TM_from_str "1RB---_1LC0RG_0LD0LC_1RE0LF_1RF1RA_0RB1RB_0RD0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42989299). vm_cast_no_check (eq_refl (Some true)). Qed.
