(* BSIM7_13235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99556698832023 ops=35930023 p=12 *)
Lemma bsim_13235_00 : halts (TM_from_str "1RB---_1LC1LF_1RD0LB_0RG1RE_1LC0RC_1RG0RC_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35930039). vm_cast_no_check (eq_refl (Some true)). Qed.
