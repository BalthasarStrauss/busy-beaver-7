(* BSIM7_9223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199429378460759 ops=41492150 p=12 *)
Lemma bsim_9223_00 : halts (TM_from_str "1RB1LF_1RC1RD_1LD0RB_0LA1LE_0LC0RC_0LG---_1RC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41492166). vm_cast_no_check (eq_refl (Some true)). Qed.
