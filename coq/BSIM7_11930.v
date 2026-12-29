(* BSIM7_11930.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51506642847 ops=20264448 p=12 *)
Lemma bsim_11930_00 : halts (TM_from_str "1RB1LB_1LC1RB_0LG1LD_0LE0LF_0RF1RC_1RB1RE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20264464). vm_cast_no_check (eq_refl (Some true)). Qed.
