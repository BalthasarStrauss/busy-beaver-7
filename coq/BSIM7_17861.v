(* BSIM7_17861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37740756553192 ops=25000012 p=7 *)
Lemma bsim_17861_00 : halts (TM_from_str "1RB1LC_1LC1RD_1LA0LC_0RE1RD_1RF0RC_0RB1RG_---0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25000028). vm_cast_no_check (eq_refl (Some true)). Qed.
