(* BSIM7_18517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39084333156 ops=23458535 p=12 *)
Lemma bsim_18517_00 : halts (TM_from_str "1RB1RG_1RC1RB_0LC1LD_---0LE_1LF1LG_0RB0LB_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23458551). vm_cast_no_check (eq_refl (Some true)). Qed.
