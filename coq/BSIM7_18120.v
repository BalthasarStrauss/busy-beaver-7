(* BSIM7_18120.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86508379508954 ops=21148006 p=10 *)
Lemma bsim_18120_00 : halts (TM_from_str "1RB0RD_0RC0LF_0RD1RA_1LE0LB_1LB1LG_0LE---_0RB1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21148022). vm_cast_no_check (eq_refl (Some true)). Qed.
