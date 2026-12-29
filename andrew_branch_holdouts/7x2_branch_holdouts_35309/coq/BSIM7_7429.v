(* BSIM7_7429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1182668228149165 ops=311870831 p=12 *)
Lemma bsim_7429_00 : halts (TM_from_str "1RB---_1RC0RC_1LD1RE_1RF0LC_0LD0RG_0RB1LE_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 311870847). vm_cast_no_check (eq_refl (Some true)). Qed.
