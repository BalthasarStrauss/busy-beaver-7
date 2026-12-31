(* BSIM7_16999.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16999) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184481150053 ops=22730682 p=10 *)
Lemma bsim_16999_00 : halts (TM_from_str "1RB1RB_1RC0RA_1RD0RG_1LE0RD_1RB0LF_1LE0LE_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730698). vm_cast_no_check (eq_refl (Some true)). Qed.
