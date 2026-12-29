(* BSIM7_1708.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=803651467 ops=4354425 p=12 *)
Lemma bsim_1708_00 : ~ halts (TM_from_str "1RB---_1LC0RD_1LF1LA_0LB0RE_1RD1LG_1LE1LD_0LD1RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 4354441). vm_cast_no_check (eq_refl (Some false)). Qed.
