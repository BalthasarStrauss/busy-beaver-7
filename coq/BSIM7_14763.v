(* BSIM7_14763.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14763) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46522826301751 ops=21776990 p=9 *)
Lemma bsim_14763_00 : halts (TM_from_str "1RB1LC_1LC1LB_1RE0LD_0RC0LG_---1RF_1RA0RF_0LB1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21777006). vm_cast_no_check (eq_refl (Some true)). Qed.
