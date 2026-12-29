(* BSIM7_14882.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30266722895 ops=24286402 p=12 *)
Lemma bsim_14882_00 : halts (TM_from_str "1RB1LF_1LC1RD_1LD0LB_0RB1RE_1RD0RA_1LG0LB_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24286418). vm_cast_no_check (eq_refl (Some true)). Qed.
