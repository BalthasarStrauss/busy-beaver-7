(* BSIM7_2753.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2753) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16453075144 ops=22174879 p=11 *)
Lemma bsim_2753_00 : halts (TM_from_str "1RB0RE_1LC1RB_0LF0LD_1RE1LD_1RA0RB_0LG1LB_---0RD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 22174895). vm_cast_no_check (eq_refl (Some true)). Qed.
