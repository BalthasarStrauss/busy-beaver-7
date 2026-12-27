(* BSIM7_11424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103789538121125 ops=47307886 p=10 *)
Lemma bsim_11424_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_1LF0RE_0LG1LC_0LA0LF_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 47307902). vm_cast_no_check (eq_refl (Some true)). Qed.
