(* BSIM7_5234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35227751102611 ops=25805670 p=12 *)
Lemma bsim_5234_00 : halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RA0RE_1RF1RE_1RD0RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25805686). vm_cast_no_check (eq_refl (Some true)). Qed.
