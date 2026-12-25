(* BSIM7_1120.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36088592224 ops=21030101 p=12 *)
Lemma bsim_1120_00 : halts (TM_from_str "1RB0LF_1LC0RF_---0LD_0LE0LB_1LA1LD_1RG0RA_1RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21030117). vm_cast_no_check (eq_refl (Some true)). Qed.
