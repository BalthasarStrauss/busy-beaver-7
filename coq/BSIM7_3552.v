(* BSIM7_3552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18746748281 ops=31632839 p=12 *)
Lemma bsim_3552_00 : halts (TM_from_str "1RB0LE_1RC---_1LD0RF_1LB1LE_0RC1LF_0RG0LA_0LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31632855). vm_cast_no_check (eq_refl (Some true)). Qed.
