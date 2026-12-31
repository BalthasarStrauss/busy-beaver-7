(* BSIM7_17467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58508928291 ops=21975591 p=12 *)
Lemma bsim_17467_00 : halts (TM_from_str "1RB0RE_1LC1RA_---0LD_1LA1LD_1LG1LF_0LE1RA_0RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21975607). vm_cast_no_check (eq_refl (Some true)). Qed.
