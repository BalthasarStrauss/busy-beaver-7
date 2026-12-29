(* BSIM7_6578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=612974153226181 ops=122875166 p=12 *)
Lemma bsim_6578_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RG_0LC0LE_1LF---_1LC1LG_1LD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 122875182). vm_cast_no_check (eq_refl (Some true)). Qed.
