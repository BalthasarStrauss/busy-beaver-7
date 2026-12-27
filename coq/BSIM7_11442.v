(* BSIM7_11442.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=248181838523988 ops=47403573 p=10 *)
Lemma bsim_11442_00 : halts (TM_from_str "1RB0LE_0RC0RA_1LD1RB_1LA1LB_1RA0LF_1LG0LD_---1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 47403589). vm_cast_no_check (eq_refl (Some true)). Qed.
