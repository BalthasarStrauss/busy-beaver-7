(* BSIM7_11353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134439495349 ops=46987588 p=12 *)
Lemma bsim_11353_00 : halts (TM_from_str "1RB0RC_0RC1LE_1RD1LD_1LA1RF_1RC0LB_1RG1RE_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46987604). vm_cast_no_check (eq_refl (Some true)). Qed.
