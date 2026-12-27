(* BSIM7_4487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28730992027984 ops=33065193 p=12 *)
Lemma bsim_4487_00 : halts (TM_from_str "1RB1RA_1RC1RE_1LD0LB_1LE1LD_0LA0LF_1LG0RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
