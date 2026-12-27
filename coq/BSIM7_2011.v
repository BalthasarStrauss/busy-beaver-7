(* BSIM7_2011.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2011) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68510809286089 ops=28944096 p=12 *)
Lemma bsim_2011_00 : halts (TM_from_str "1RB0LF_1LC0RD_1RD0LD_1RA1RE_1RF---_1RC1LG_1RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28944112). vm_cast_no_check (eq_refl (Some true)). Qed.
