(* BSIM7_9082.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9082) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33908984235604 ops=22385425 p=12 *)
Lemma bsim_9082_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE0LG_1RF0RA_1LE0LC_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22385441). vm_cast_no_check (eq_refl (Some true)). Qed.
