(* BSIM7_8952.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42753204044110 ops=41202542 p=12 *)
Lemma bsim_8952_00 : halts (TM_from_str "1RB0LE_0RC1RF_0LD---_1RE0RG_1LA1LE_0RA1RG_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41202558). vm_cast_no_check (eq_refl (Some true)). Qed.
