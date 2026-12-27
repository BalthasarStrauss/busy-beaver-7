(* BSIM7_11436.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90306012617395 ops=47356969 p=4 *)
Lemma bsim_11436_00 : halts (TM_from_str "1RB0LE_0RC0LC_1RD1RE_1LB1RG_1RA0LF_1LB1LE_0RB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 47356985). vm_cast_no_check (eq_refl (Some true)). Qed.
