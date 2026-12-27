(* BSIM7_4724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90479577021532 ops=33789205 p=10 *)
Lemma bsim_4724_00 : halts (TM_from_str "1RB0RA_1RC1LC_1LD1RA_0LF1LE_1LD1LC_1LG0LC_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33789221). vm_cast_no_check (eq_refl (Some true)). Qed.
