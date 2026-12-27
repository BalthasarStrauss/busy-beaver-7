(* BSIM7_4650.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66039639271073 ops=22940519 p=12 *)
Lemma bsim_4650_00 : halts (TM_from_str "1RB0RG_0RC---_1LD1LF_0LE0LC_1RE1RF_1LC0LA_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22940535). vm_cast_no_check (eq_refl (Some true)). Qed.
