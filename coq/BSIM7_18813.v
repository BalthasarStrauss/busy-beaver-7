(* BSIM7_18813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90614178316 ops=24962416 p=12 *)
Lemma bsim_18813_00 : halts (TM_from_str "1RB1RG_0RC0RA_1LD---_0LE0RD_1LG1LF_0RA1LF_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24962432). vm_cast_no_check (eq_refl (Some true)). Qed.
