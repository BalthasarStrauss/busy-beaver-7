(* BSIM7_7594.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21568771882439 ops=25254839 p=3 *)
Lemma bsim_7594_00 : halts (TM_from_str "1RB1LC_0RC0RB_0LD1LF_1LE0RG_1LB1LC_0LG---_1RA0LE") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 25254855). vm_cast_no_check (eq_refl (Some true)). Qed.
