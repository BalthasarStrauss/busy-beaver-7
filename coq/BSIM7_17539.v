(* BSIM7_17539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10675937132334 ops=21197009 p=12 *)
Lemma bsim_17539_00 : halts (TM_from_str "1RB0RD_0RC0LD_1LD0RA_0LE1RE_0RA0LF_1LG---_0LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21197025). vm_cast_no_check (eq_refl (Some true)). Qed.
