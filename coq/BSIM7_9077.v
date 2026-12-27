(* BSIM7_9077.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9077) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10986741029074 ops=22301118 p=12 *)
Lemma bsim_9077_00 : halts (TM_from_str "1RB1RE_1LC1RB_0LD0LB_1LE1LF_1RA0RE_1RF0LG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22301134). vm_cast_no_check (eq_refl (Some true)). Qed.
