(* BSIM7_1253.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1253) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11728145001527 ops=22542833 p=12 *)
Lemma bsim_1253_00 : halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0LC0LD_1RF0RG_0RA0RC_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22542849). vm_cast_no_check (eq_refl (Some true)). Qed.
