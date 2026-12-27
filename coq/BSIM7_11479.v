(* BSIM7_11479.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11479) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154512678189 ops=47483425 p=12 *)
Lemma bsim_11479_00 : halts (TM_from_str "1RB1LE_1RC0RC_1LD0LG_1LA0RE_---1LF_0LC1LG_1RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47483441). vm_cast_no_check (eq_refl (Some true)). Qed.
