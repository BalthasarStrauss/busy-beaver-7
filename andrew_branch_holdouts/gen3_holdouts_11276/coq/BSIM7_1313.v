(* BSIM7_1313.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18273972393398330 ops=480577492 p=12 *)
Lemma bsim_1313_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 480577508). vm_cast_no_check (eq_refl (Some true)). Qed.
