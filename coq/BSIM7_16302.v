(* BSIM7_16302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11673117797293 ops=21220847 p=12 *)
Lemma bsim_16302_00 : halts (TM_from_str "1RB0RE_1RC0LD_1LD1RE_0LB1LB_1RA0LF_0LF1LG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21220863). vm_cast_no_check (eq_refl (Some true)). Qed.
