(* BSIM7_11325.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127636172470963 ops=46838863 p=12 *)
Lemma bsim_11325_00 : halts (TM_from_str "1RB1LE_0LC1RC_1LD0RC_1LA0LG_1RD0LF_1LC1LF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46838879). vm_cast_no_check (eq_refl (Some true)). Qed.
