(* BSIM7_15569.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91701510272270 ops=23584932 p=12 *)
Lemma bsim_15569_00 : halts (TM_from_str "1RB1RE_0RC1RE_1LD1RG_0RB---_1LF1RA_0LA0LF_0RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23584948). vm_cast_no_check (eq_refl (Some true)). Qed.
