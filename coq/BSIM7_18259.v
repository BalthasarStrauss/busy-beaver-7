(* BSIM7_18259.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18259) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31735701942 ops=22352503 p=3 *)
Lemma bsim_18259_00 : halts (TM_from_str "1RB---_1LC0RD_1LE1RB_0RE0LG_1RF0LB_1LD0RE_1LF0LA") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 22352519). vm_cast_no_check (eq_refl (Some true)). Qed.
