(* BSIM7_15715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86271114731350 ops=27198448 p=10 *)
Lemma bsim_15715_00 : halts (TM_from_str "1RB0RG_1LC1RE_1LB1RD_0RB0LC_1RA1LF_1RD0LF_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27198464). vm_cast_no_check (eq_refl (Some true)). Qed.
