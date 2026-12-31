(* BSIM7_18608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26603070297068 ops=23836286 p=12 *)
Lemma bsim_18608_00 : halts (TM_from_str "1RB---_0RC1RF_1LD0LG_0LE0LD_1RA1LD_1RB0RG_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23836302). vm_cast_no_check (eq_refl (Some true)). Qed.
