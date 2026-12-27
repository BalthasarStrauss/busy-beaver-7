(* BSIM7_6681.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6681) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62424241031980 ops=23041146 p=12 *)
Lemma bsim_6681_00 : halts (TM_from_str "1RB1LF_0LC1RG_1LE0LD_0LB1LC_1RF1LA_---0RG_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23041162). vm_cast_no_check (eq_refl (Some true)). Qed.
