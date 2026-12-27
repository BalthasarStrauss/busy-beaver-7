(* BSIM7_2145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113469209648 ops=30387074 p=12 *)
Lemma bsim_2145_00 : halts (TM_from_str "1RB1RD_1LC1LF_1LE1LD_1RA0RB_1RG1LF_0LC0LD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30387090). vm_cast_no_check (eq_refl (Some true)). Qed.
