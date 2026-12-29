(* BSIM7_3506.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51152024287179 ops=30739549 p=12 *)
Lemma bsim_3506_00 : halts (TM_from_str "1RB---_1RC0LD_0LD1RG_1RG1RE_1LF1RA_0LD0LF_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30739565). vm_cast_no_check (eq_refl (Some true)). Qed.
