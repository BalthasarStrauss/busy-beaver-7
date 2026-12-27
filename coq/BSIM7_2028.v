(* BSIM7_2028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7397748523007 ops=29158335 p=12 *)
Lemma bsim_2028_00 : halts (TM_from_str "1RB1RE_1RC0RC_1LD0RB_1RC1RA_0LF---_0LA0LG_1LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29158351). vm_cast_no_check (eq_refl (Some true)). Qed.
