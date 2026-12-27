(* BSIM7_3196.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3196) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26172973991 ops=23557561 p=12 *)
Lemma bsim_3196_00 : halts (TM_from_str "1RB0LA_1LC0RF_1RF0LD_0LE1LC_0RC0LG_0RB1LA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23557577). vm_cast_no_check (eq_refl (Some true)). Qed.
