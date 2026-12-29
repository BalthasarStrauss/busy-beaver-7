(* BSIM7_15071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101265289614776 ops=25706888 p=12 *)
Lemma bsim_15071_00 : halts (TM_from_str "1RB---_1RC1RB_0RD1RA_1RE0RG_1LF0RB_1LD0LF_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25706904). vm_cast_no_check (eq_refl (Some true)). Qed.
