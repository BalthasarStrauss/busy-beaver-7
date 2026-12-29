(* BSIM7_13269.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13269) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233296474154730 ops=40548055 p=12 *)
Lemma bsim_13269_00 : halts (TM_from_str "1RB0RF_0RC0LA_1RD0RC_1LE1RG_0LA0LE_0LC---_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40548071). vm_cast_no_check (eq_refl (Some true)). Qed.
