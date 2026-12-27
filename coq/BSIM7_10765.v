(* BSIM7_10765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=440009609249127 ops=45158302 p=12 *)
Lemma bsim_10765_00 : halts (TM_from_str "1RB0LB_1LC0RB_1LD0RC_0LE0LF_1RA0LE_1LG1LE_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45158318). vm_cast_no_check (eq_refl (Some true)). Qed.
