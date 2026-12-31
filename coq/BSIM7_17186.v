(* BSIM7_17186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=143570137844146 ops=23977429 p=6 *)
Lemma bsim_17186_00 : halts (TM_from_str "1RB1RC_1LA0RC_0RG1RD_1LE1RA_1LB1LF_1LE0LE_---1LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23977445). vm_cast_no_check (eq_refl (Some true)). Qed.
