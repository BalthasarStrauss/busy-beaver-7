(* BSIM7_4592.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4592) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813056439 ops=54157991 p=12 *)
Lemma bsim_4592_00 : halts (TM_from_str "1RB0LG_1LC0RD_---0LD_1LE1RD_1LA0LF_0RE1LF_1LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54158007). vm_cast_no_check (eq_refl (Some true)). Qed.
