(* BSIM7_2400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32356833688596 ops=15868391 p=8 *)
Lemma bsim_2400_00 : halts (TM_from_str "1RB0LA_0RC1RG_1LD1RC_1LA0RE_0RF1RE_1LG0RA_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 15868407). vm_cast_no_check (eq_refl (Some true)). Qed.
