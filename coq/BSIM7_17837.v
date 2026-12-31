(* BSIM7_17837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38633040662509 ops=24909434 p=12 *)
Lemma bsim_17837_00 : halts (TM_from_str "1RB0RD_0RC0RG_1LC1RD_1RA0LE_1LD1RF_0LD---_0RE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24909450). vm_cast_no_check (eq_refl (Some true)). Qed.
