(* BSIM7_5771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=10121802064665 ops=25952983 p=6 *)
Lemma bsim_5771_00 : ~ halts (TM_from_str "1RB0LF_0RC1RA_1LD0RB_1LE---_0LD0LA_1LG0RE_1LF0LA") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 25952999). vm_cast_no_check (eq_refl (Some false)). Qed.
