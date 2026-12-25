(* BSIM7_437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78624771540 ops=54821924 p=12 *)
Lemma bsim_437_00 : halts (TM_from_str "1RB0LE_1RC---_1LD1RC_1LA1LE_0RC0LF_1RG1LF_1RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54821940). vm_cast_no_check (eq_refl (Some true)). Qed.
