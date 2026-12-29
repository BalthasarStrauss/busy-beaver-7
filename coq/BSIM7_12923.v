(* BSIM7_12923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737622582764 ops=40824839 p=8 *)
Lemma bsim_12923_00 : halts (TM_from_str "1RB1LE_0RC0RG_1LD0RF_1LA1LD_1RC0LC_---1RG_1LG1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40824855). vm_cast_no_check (eq_refl (Some true)). Qed.
