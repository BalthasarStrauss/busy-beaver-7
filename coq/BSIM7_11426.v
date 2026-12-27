(* BSIM7_11426.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11426) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103789497659753 ops=47307886 p=10 *)
Lemma bsim_11426_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD1RB_1LE1LD_0LA0LE_0LG1LC_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 47307902). vm_cast_no_check (eq_refl (Some true)). Qed.
