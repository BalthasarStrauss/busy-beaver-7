(* BSIM7_16442.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12222205761655 ops=21912967 p=12 *)
Lemma bsim_16442_00 : halts (TM_from_str "1RB0RG_1LC0LE_1LA0LD_0RE0RD_1LF1RD_1LB0LA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21912983). vm_cast_no_check (eq_refl (Some true)). Qed.
