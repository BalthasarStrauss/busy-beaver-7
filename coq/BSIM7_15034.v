(* BSIM7_15034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12557580239871 ops=22024947 p=12 *)
Lemma bsim_15034_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_1LE0LG_0LA1LC_1LD---_1LE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22024963). vm_cast_no_check (eq_refl (Some true)). Qed.
