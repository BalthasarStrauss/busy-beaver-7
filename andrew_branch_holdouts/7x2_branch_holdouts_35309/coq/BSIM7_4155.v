(* BSIM7_4155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107816310742 ops=46493128 p=6 *)
Lemma bsim_4155_00 : halts (TM_from_str "1RB---_1LC0LG_1RD1LB_0LE0RD_0RC1LF_0LB0LA_1LB0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 46493144). vm_cast_no_check (eq_refl (Some true)). Qed.
