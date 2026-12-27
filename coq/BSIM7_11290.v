(* BSIM7_11290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=207931668458847 ops=46821721 p=8 *)
Lemma bsim_11290_00 : halts (TM_from_str "1RB1RC_0RC0RF_1LD0RG_0LE---_0LG1RF_0LB0LE_1RA0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
