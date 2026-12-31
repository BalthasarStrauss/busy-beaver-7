(* BSIM7_17284.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301641204449 ops=24246707 p=12 *)
Lemma bsim_17284_00 : halts (TM_from_str "1RB---_1LC0LB_1LF0RD_1LF0RE_1RD0LA_0LG0RB_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.
