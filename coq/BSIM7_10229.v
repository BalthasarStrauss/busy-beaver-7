(* BSIM7_10229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78191158056247 ops=43836519 p=12 *)
Lemma bsim_10229_00 : halts (TM_from_str "1RB0RA_1LC1RG_1RD0LD_1LB0RE_1RA1RF_0RD1LF_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43836535). vm_cast_no_check (eq_refl (Some true)). Qed.
