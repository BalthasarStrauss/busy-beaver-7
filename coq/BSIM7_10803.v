(* BSIM7_10803.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10803) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=340186014698070 ops=45375543 p=6 *)
Lemma bsim_10803_00 : halts (TM_from_str "1RB0RF_0LC1RG_0LD1LC_1RE0LA_1RA1RD_0RD0LF_0LF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45375559). vm_cast_no_check (eq_refl (Some true)). Qed.
