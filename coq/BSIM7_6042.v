(* BSIM7_6042.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6042) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117551138648960 ops=37198216 p=7 *)
Lemma bsim_6042_00 : halts (TM_from_str "1RB0RC_0LA---_1RD0RG_1LE0RC_1RA1LF_1LE0LF_1RF1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37198232). vm_cast_no_check (eq_refl (Some true)). Qed.
