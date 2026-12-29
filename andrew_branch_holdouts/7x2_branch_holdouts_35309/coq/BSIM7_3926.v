(* BSIM7_3926.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18072940531528 ops=36147431 p=9 *)
Lemma bsim_3926_00 : halts (TM_from_str "1RB---_1LC0LB_0LD1LB_1LE1LA_1RF0RE_0RG0RE_0LA0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36147447). vm_cast_no_check (eq_refl (Some true)). Qed.
