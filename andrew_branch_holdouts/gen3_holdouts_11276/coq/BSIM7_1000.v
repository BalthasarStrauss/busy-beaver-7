(* BSIM7_1000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813046255 ops=54157991 p=12 *)
Lemma bsim_1000_00 : halts (TM_from_str "1RB1LC_1LC0RD_0RG0LD_1LE1RD_1LA0LF_0RE1LF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54158007). vm_cast_no_check (eq_refl (Some true)). Qed.
