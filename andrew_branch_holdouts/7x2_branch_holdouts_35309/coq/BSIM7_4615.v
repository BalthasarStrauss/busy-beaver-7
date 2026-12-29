(* BSIM7_4615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813046254 ops=54157991 p=12 *)
Lemma bsim_4615_00 : halts (TM_from_str "1RB1LG_1LC0RD_---0LD_1LE1RD_1LA0LF_0RE1LF_1LB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54158007). vm_cast_no_check (eq_refl (Some true)). Qed.
