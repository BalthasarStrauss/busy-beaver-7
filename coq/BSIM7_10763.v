(* BSIM7_10763.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10763) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=303697353148 ops=45135820 p=12 *)
Lemma bsim_10763_00 : halts (TM_from_str "1RB---_0LC0RF_1LG1LD_0LE0RC_1LF0LF_1LB0RG_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45135836). vm_cast_no_check (eq_refl (Some true)). Qed.
