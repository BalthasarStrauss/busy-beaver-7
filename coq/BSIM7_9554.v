(* BSIM7_9554.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=808141156531869 ops=42664123 p=10 *)
Lemma bsim_9554_00 : halts (TM_from_str "1RB1RE_0LC1RB_0LD0RC_1LE0RF_1RD0LB_1RA1RG_0LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42664139). vm_cast_no_check (eq_refl (Some true)). Qed.
