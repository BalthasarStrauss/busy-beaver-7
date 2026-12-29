(* BSIM7_1639.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1639) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=936422460677 ops=3884112 p=12 *)
Lemma bsim_1639_00 : halts (TM_from_str "1RB0RE_1LC1LB_1LD0LB_1RE1RG_0RA0LF_---0RG_1RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3884128). vm_cast_no_check (eq_refl (Some true)). Qed.
