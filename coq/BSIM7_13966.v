(* BSIM7_13966.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13966) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5439134109052 ops=21631690 p=8 *)
Lemma bsim_13966_00 : halts (TM_from_str "1RB1LE_0LC1RB_1RD0RC_1LA1RF_0LA1LE_1RG0RD_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21631706). vm_cast_no_check (eq_refl (Some true)). Qed.
