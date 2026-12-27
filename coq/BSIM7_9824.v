(* BSIM7_9824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11497837641871 ops=43061267 p=8 *)
Lemma bsim_9824_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1LE0LG_1LF1LE_1RC0LE_1LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43061283). vm_cast_no_check (eq_refl (Some true)). Qed.
