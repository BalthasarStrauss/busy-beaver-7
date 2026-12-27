(* BSIM7_4841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173850193175 ops=30730528 p=8 *)
Lemma bsim_4841_00 : halts (TM_from_str "1RB0LF_0RC0RA_0RD1RA_1RE0LE_1LF0RG_1LA0LE_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30730544). vm_cast_no_check (eq_refl (Some true)). Qed.
