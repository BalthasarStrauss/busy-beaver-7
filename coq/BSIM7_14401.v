(* BSIM7_14401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61036390234009 ops=20235446 p=12 *)
Lemma bsim_14401_00 : halts (TM_from_str "1RB0LE_0RC0RG_0LD0RG_1LA0RF_0LF---_0LG1LF_1LD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20235462). vm_cast_no_check (eq_refl (Some true)). Qed.
