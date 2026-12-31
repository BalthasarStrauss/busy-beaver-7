(* BSIM7_16503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48136240774200 ops=22076509 p=3 *)
Lemma bsim_16503_00 : halts (TM_from_str "1RB0LF_0RC0RA_1LD1LF_0LE0RB_1LA0RB_1LG---_1LD0RG") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 22076525). vm_cast_no_check (eq_refl (Some true)). Qed.
