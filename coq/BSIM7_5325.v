(* BSIM7_5325.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22100110595 ops=34324722 p=12 *)
Lemma bsim_5325_00 : halts (TM_from_str "1RB---_1RC1LF_1LD0RD_0LG0RE_1LB1RE_1LD0LB_1RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34324738). vm_cast_no_check (eq_refl (Some true)). Qed.
