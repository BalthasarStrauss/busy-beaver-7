(* BSIM7_3180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43778252669696 ops=21247293 p=12 *)
Lemma bsim_3180_00 : halts (TM_from_str "1RB1LC_0LA1RE_1LD1LF_1RB1LG_0RB0RC_0LB0RE_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21247309). vm_cast_no_check (eq_refl (Some true)). Qed.
