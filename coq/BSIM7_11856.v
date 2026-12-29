(* BSIM7_11856.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30910423197 ops=30639178 p=12 *)
Lemma bsim_11856_00 : halts (TM_from_str "1RB0LG_0LC0RE_0LD1LC_1RA1RD_1RF0RB_1LD---_0RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30639194). vm_cast_no_check (eq_refl (Some true)). Qed.
