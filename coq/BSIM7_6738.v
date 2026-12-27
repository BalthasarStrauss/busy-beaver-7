(* BSIM7_6738.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28147536818193 ops=30291341 p=12 *)
Lemma bsim_6738_00 : halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LA_0LF1LD_1RB1LD_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30291357). vm_cast_no_check (eq_refl (Some true)). Qed.
