(* BSIM7_6683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51090748642 ops=23203542 p=12 *)
Lemma bsim_6683_00 : halts (TM_from_str "1RB1LF_1RC1RB_1RD1RG_0LE1LA_---1LD_1RE1RG_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23203558). vm_cast_no_check (eq_refl (Some true)). Qed.
