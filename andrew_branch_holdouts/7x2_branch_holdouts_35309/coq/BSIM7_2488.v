(* BSIM7_2488.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15906558415916 ops=17141422 p=12 *)
Lemma bsim_2488_00 : halts (TM_from_str "1RB---_0RC1RE_1RD1LF_0LB0RD_1LC0RG_0LE0LG_1LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17141438). vm_cast_no_check (eq_refl (Some true)). Qed.
