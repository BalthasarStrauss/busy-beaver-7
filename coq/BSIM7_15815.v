(* BSIM7_15815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40721209775206 ops=27426843 p=12 *)
Lemma bsim_15815_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_1LE0LG_0LF1LC_1LA0RD_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27426859). vm_cast_no_check (eq_refl (Some true)). Qed.
