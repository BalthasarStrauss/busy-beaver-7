(* BSIM7_16910.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16910) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121221465259615 ops=21102819 p=8 *)
Lemma bsim_16910_00 : halts (TM_from_str "1RB1LA_1LC1RE_0RA0LD_1LC1LF_1RA0RB_0LG0LC_---0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21102835). vm_cast_no_check (eq_refl (Some true)). Qed.
