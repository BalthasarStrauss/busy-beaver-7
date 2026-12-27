(* BSIM7_11213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98344499163022 ops=46580531 p=12 *)
Lemma bsim_11213_00 : halts (TM_from_str "1RB---_0RC1RG_0LD0RF_1LE0RE_1RF0LE_1RB0LA_1RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46580547). vm_cast_no_check (eq_refl (Some true)). Qed.
