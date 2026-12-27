(* BSIM7_5999.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5999) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25244458007873 ops=33104833 p=8 *)
Lemma bsim_5999_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LD1LA_1LE0LG_1RC1LD_1RF0LB_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33104849). vm_cast_no_check (eq_refl (Some true)). Qed.
