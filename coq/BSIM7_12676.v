(* BSIM7_12676.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53528864741201 ops=27785197 p=12 *)
Lemma bsim_12676_00 : halts (TM_from_str "1RB1RA_0RC1LE_1RD0RG_1LE0RF_0LA0LF_1RA0LE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27785213). vm_cast_no_check (eq_refl (Some true)). Qed.
